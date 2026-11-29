module

public import DeBruijn.TreeFast
public import DeBruijn.TreeBijection

/-!
# The inverse using child counts and the same monotone cursor

Give each edge one input cell, containing its parent. The number of remaining
copies is now the number of remaining children, so the least-ready elimination
is exactly least-leaf peeling. The resulting transcript is grouped by original
destination in one backwards pass.
-/

@[expose] public section

namespace DeBruijn.Bidkhori.Fast

variable {V E : Type*} [Fintype E] [LinearOrder E]
variable {G : ArcGraph V E} {r : E} {M N : ℕ}

/-- This auxiliary graph only supplies row addresses: the row of edge `e` is `e`. -/
def byEdge (E : Type*) : ArcGraph E E := ⟨id,id⟩

private def childRows (T : G.LineTree r) (S : Finset E) : Rows E E :=
  fun e => if e ∈ S then [T.parent e] else []

private theorem eligible_childRows (T : G.LineTree r) (S : Finset E) :
    eligible S (childRows T S) = leaves T S := by
  ext f
  simp only [eligible, leaves, Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h g hg he
    exact h g (by simp [childRows, hg, he])
  · intro h g
    by_cases hg : g ∈ S
    · simpa [childRows, hg, eq_comm] using h g hg
    · simp [childRows, hg]

omit [Fintype E] in
private theorem remove_childRows (T : G.LineTree r) (S : Finset E) {f : E} (hf : f ∈ S) :
    removeHead f (childRows T S) = childRows T (S.erase f) := by
  funext x
  by_cases h : x = f
  · subst x; simp [childRows, removeHead, hf]
  · simp [childRows, removeHead, h]

/-- A leaf-peeling transcript is accepted by the array runner with singleton
rows. This identifies the actual parent/child readiness test at every step. -/
private theorem inverseTrace (T : G.LineTree r) (S : Finset E) :
    DecodeTrace (byEdge E) S (childRows T S) (parentLog T (peel T S)) := by
  rw [peel]
  split
  next h =>
    let f := (leaves T S).min' (leaves_nonempty T S h)
    have hf : f ∈ leaves T S := Finset.min'_mem _ _
    have hS : f ∈ S := by
      have h' := hf
      simp only [leaves, Finset.mem_filter] at h'
      exact h'.1
    apply DecodeTrace.cons (rest := [])
    · rw [eligible_childRows]; exact hf
    · rw [eligible_childRows]; exact fun e he => Finset.min'_le _ _ he
    · change childRows T S f = [T.parent f]
      simp [childRows, hS]
    · change DecodeTrace _ _ (removeHead f (childRows T S)) _
      rw [remove_childRows T S hS]
      exact inverseTrace T (S.erase f)
  next hs =>
    have eq : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst S
    exact .nil (fun _ => by simp [childRows])
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hS

variable [DecidableEq V]

/-- Store each emitted parent in the bucket indexed by the target of its child. -/
def groupLog (G : ArcGraph V E) (vc : V ≃ Fin N) (log : List (E × Option E)) :
    Vector (List (Option E)) N :=
  log.foldr (fun entry acc =>
    let i := (vc (G.dst entry.1)).val
    acc.set i (entry.2 :: acc[i])) (Vector.replicate N [])

omit [Fintype E] [LinearOrder E] in
theorem groupLog_get (G : ArcGraph V E) (vc : V ≃ Fin N) (log : List (E × Option E)) (v : V) :
    (groupLog G vc log)[(vc v).val] = writeRows G log v := by
  induction log with
  | nil => simp [groupLog, writeRows]
  | cons x xs ih =>
    obtain ⟨f,g⟩ := x
    by_cases hv : G.dst f = v
    · simp [groupLog, hv, writeRows] at ih ⊢
      exact ih
    · have hn : (vc (G.dst f)).val ≠ (vc v).val := fun eq => hv (vc.injective (Fin.ext eq))
      simp [groupLog, hv, writeRows, hn] at ih ⊢
      exact ih

/-- Executable linear-scan inverse stage, ending with the recovered queues
in vertex address order. The second component counts cursor probes. -/
def inverseRun (G : ArcGraph V E) (ec : E ≃o Fin M) (vc : V ≃ Fin N) {f : E}
    (T : G.LineTree f) : Option (Vector (List (Option E)) N × ℕ) := do
  let (log, reads) ← run (byEdge E) ec ec.toEquiv (fun e => [T.parent e])
  return (groupLog G vc log, reads)

variable [Fintype V]

/-- The optimized inverse returns the queues of the true inverse bijection.
Its initialization reads one parent per edge, its loop takes `M` steps with
at most `M` cursor probes in total, and grouping visits the `M` log entries once. -/
theorem inverseRun_correct (G : ArcGraph V E) (positive : ∀ v, 0 < G.indegree v)
    (ec : E ≃o Fin M) (vc : V ≃ Fin N) {f : E} (T : G.LineTree f) :
    ∃ tab reads, inverseRun G ec vc T = some (tab, reads) ∧ reads ≤ M ∧
      ∀ v, tab[(vc v).val] = arrayRows G ((treeArrayEquiv G positive).symm ⟨f,T⟩) v := by
  have h := run_eq ec ec.toEquiv (inverseTrace T Finset.univ)
  have eq : childRows T Finset.univ = fun e => [T.parent e] := by
    funext e; simp [childRows]
  rw [eq] at h
  obtain ⟨reads, hle, hrun⟩ := h
  refine ⟨groupLog G vc (parentLog T (peel T Finset.univ)), reads, ?_, hle, ?_⟩
  · simp [inverseRun, hrun]
  · intro v
    rw [treeArrayEquiv_inverse_rows, groupLog_get]

/-- Size of every pass in the inverse stage. The initializer visits exactly
`M` singleton cells, the elimination and grouping passes process the same
`M` transcript entries, and the result stores exactly `M` list entries across
all vertices, including the root marker. -/
theorem inverseRun_passes (G : ArcGraph V E) (positive : ∀ v, 0 < G.indegree v)
    (ec : E ≃o Fin M) (vc : V ≃ Fin N) {f : E} (T : G.LineTree f) :
    ∃ tab reads, inverseRun G ec vc T = some (tab, reads) ∧ reads ≤ M ∧
      rowEntries (fun e => [T.parent e]) = M ∧
      (parentLog T (peel T Finset.univ)).length = M ∧
      (List.ofFn fun i : Fin N => (tab[i.val]).length).sum = M := by
  obtain ⟨tab, reads, run, hread, htab⟩ := inverseRun_correct G positive ec vc T
  have hM : Fintype.card E = M := (Fintype.card_congr ec.toEquiv).trans (Fintype.card_fin _)
  refine ⟨tab, reads, run, hread, ?_, ?_, ?_⟩
  · simp [rowEntries, hM]
  · simpa [parentLog, hM] using (peel_perm T Finset.univ).length_eq
  · have htab' (i : Fin N) : (tab[i.val]).length =
        (arrayRows G ((treeArrayEquiv G positive).symm ⟨f,T⟩) (vc.symm i)).length := by
      simpa using congrArg List.length (htab (vc.symm i))
    simp_rw [htab']
    rw [List.sum_ofFn, vc.symm.sum_comp (fun v =>
        (arrayRows G ((treeArrayEquiv G positive).symm ⟨f,T⟩) v).length)]
    exact (residual_entries (arrayRows_valid positive _)).trans (by simpa using hM)

end DeBruijn.Bidkhori.Fast
