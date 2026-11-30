module

public import DeBruijn.TreeArray
public import DeBruijn.TreeCounters

/-! # The array implementation of the forward tree-array map

The proof is a refinement of the complete Bidkhori–Kishore elimination
transcript. The row table holds heads of lists, and a counter table holds
the remaining occurrences of each edge. On taking an edge, exactly one
row advances and at most one other edge becomes ready. This connects the
least-ready cursor's amortized scan bound to every initialized tree array.
-/

@[expose] public section

namespace DeBruijn.Bidkhori.Fast

open DeBruijn.TreeArray

variable {V E : Type*} [Fintype V] [DecidableEq V] [LinearOrder E] {M N : ℕ}

def ready (count : Vector ℕ M) (i : ℕ) : Bool :=
  if h : i < M then count[i] == 0 else false

omit [DecidableEq V] in
private theorem ready_iff {ec : E ≃o Fin M} {S : Finset E} {rows : Rows V E}
    {a : Vector ℕ M} (h : Rep ec S rows a) (e : E) :
    ready a (ec e).val = true ↔ e ∈ eligible S rows := by
  simpa [ready, (ec e).isLt] using rep_zero h e

private theorem ready_lt {a : Vector ℕ M} {i : ℕ} (h : ready a i = true) : i < M := by
  by_contra! hn
  simp [ready, show ¬i < M by omega] at h

/-- Removing the first entry of one row can release only the edge it names. -/
private theorem newlyEligible {S : Finset E} {rows : Rows V E} {f e : E} {v : V}
    {g : Option E} {rest : List (Option E)} (head : rows v = g :: rest)
    (before : e ∉ eligible S rows) (after : e ∈ eligible (S.erase f) (removeHead v rows)) :
    g = some e := by
  by_contra ne
  obtain ⟨hs, hn⟩ := Finset.mem_filter.mp after
  apply before
  refine Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hs).2, ?_⟩
  intro w he
  apply hn w
  by_cases eq : w = v
  · subst w
    rw [head] at he
    simpa [removeHead,head] using (List.mem_cons.mp he).resolve_left (Ne.symm ne)
  · simpa [removeHead,eq] using he

/-- Tail-recursive elimination. Each selected edge contributes one entry to the
reversed log and its scan probes to the running total. The first empty row or
out-of-range selection aborts the walk. -/
def walkAux (G : ArcGraph V E) (ec : E ≃o Fin M) (vc : V ≃ Fin N) :
    ℕ → Vector (List (Option E)) N → Vector ℕ M → Cursor →
    List (E × Option E) → ℕ → Option (List (E × Option E) × ℕ)
  | 0, _, _, _, revLog, probes => some (revLog.reverse, probes)
  | n+1, tab, a, s, revLog, probes =>
    let sel := select M (ready a) s
    if bound : sel.edge < M then
      let f := ec.symm ⟨sel.edge, bound⟩
      let v := vc (G.dst f)
      match tab[v.val] with
      | [] => none
      | g :: tail =>
        let g' := g.map ec
        let a' := update a (ec f) g'
        let next := advance sel.pos (ready a') (g'.elim M Fin.val)
        walkAux G ec vc n (tab.set v.val tail) a' next ((f,g) :: revLog) (probes + sel.probes)
    else none

/-- Return the transcript in chronological order, together with the number of
counter reads by the monotone scan. -/
def walk (G : ArcGraph V E) (ec : E ≃o Fin M) (vc : V ≃ Fin N) (fuel : ℕ)
    (tab : Vector (List (Option E)) N) (a : Vector ℕ M) (s : Cursor) :=
  walkAux G ec vc fuel tab a s [] 0

private theorem walkAux_refines {G : ArcGraph V E} (ec : E ≃o Fin M) (vc : V ≃ Fin N)
    {S : Finset E} {rows : Rows V E} {log : List (E × Option E)}
    (tr : DecodeTrace G S rows log) (tab : Vector (List (Option E)) N)
    (a : Vector ℕ M) (s : Cursor) (ht : ∀ v, tab[(vc v).val] = rows v)
    (ha : Rep ec S rows a) (hv : Valid M (ready a) s) :
    ∀ revLog probes, ∃ reads,
      walkAux G ec vc S.card tab a s revLog probes = some (revLog.reverse ++ log,probes+reads) ∧
      s.pos + reads ≤ M := by
  induction tr generalizing tab a s with
  | nil h =>
    intro revLog probes
    exact ⟨0, by simp [walkAux], by simpa using hv.bound⟩
  | @cons S rows f g rest log hf hl hh tail ih =>
    let sel := select M (ready a) s
    have hit := (ready_iff ha f).mpr hf
    have hex : ∃ i < M, ready a i = true := ⟨(ec f).val, (ec f).isLt, hit⟩
    have hs : Selected M (ready a) s sel := select_spec hv hex
    have hf' : f ∈ S := (Finset.mem_filter.mp hf).1
    let picked : Fin M := ⟨sel.edge,hs.edge_lt⟩
    have hrdy : ec.symm picked ∈ eligible S rows :=
      (ready_iff ha _).mp (by simpa [picked] using hs.ready_edge)
    have he : sel.edge = (ec f).val := by
      apply Nat.le_antisymm (hs.least _ hit)
      have hle := ec.monotone (hl _ hrdy)
      rw [ec.apply_symm_apply] at hle
      exact hle
    have hpick : ec.symm picked = f := by
      have : picked = ec f := Fin.ext he
      simp [this]
    let a' := update a (ec f) (g.map ec)
    let tab' := tab.set (vc (G.dst f)).val rest
    let cand := (g.map ec).elim M Fin.val
    let next := advance sel.pos (ready a') cand
    have hrep : Rep ec (S.erase f) (removeHead (G.dst f) rows) a' := update_rep ha hf hh
    have htab : ∀ v, tab'[(vc v).val] = removeHead (G.dst f) rows v := by
      intro v
      by_cases eq : v = G.dst f
      · subst v; simp [tab',removeHead,hh]
      · have ne : (vc (G.dst f)).val ≠ (vc v).val := fun e => eq (vc.injective (Fin.ext e.symm))
        simp [tab',removeHead,eq,ht,ne]
    have hval : Valid M (ready a') next := by
      apply advance_valid hs cand
      · rw [he]
        cases hb : ready a' (ec f).val with
        | false => rfl
        | true =>
          have := (Finset.mem_filter.mp ((ready_iff hrep f).mp hb)).1
          simp at this
      · intro i before after
        let n : Fin M := ⟨i, ready_lt after⟩
        let e := ec.symm n
        have en : ec e = n := ec.apply_symm_apply n
        have no : e ∉ eligible S rows := by
          intro yes
          have := (ready_iff ha e).mpr yes
          rw [en] at this
          exact Bool.noConfusion (before.symm.trans this)
        have yes : e ∈ eligible (S.erase f) (removeHead (G.dst f) rows) :=
          (ready_iff hrep e).mp (by rw [en]; exact after)
        have gg := newlyEligible hh no yes
        simp [cand, gg, en, n]
    intro revLog probes
    obtain ⟨reads,hr,hle⟩ := ih tab' a' next htab hrep hval ((f,g)::revLog) (probes+sel.probes)
    refine ⟨sel.probes+reads,?_,?_⟩
    · have hcard := Finset.card_erase_add_one hf'
      rw [← hcard, walkAux]
      change (if h : sel.edge < M then _ else _) = _
      rw [dite_eq_left hs.edge_lt]
      change (match tab[(vc (G.dst (ec.symm picked))).val] with
        | [] => none
        | _ :: _ => _) = _
      simp only [hpick, ht, hh]
      change walkAux G ec vc (S.erase f).card (tab.set (vc (G.dst (ec.symm picked))).val rest)
        (update a (ec (ec.symm picked)) (g.map ec))
        (advance sel.pos (ready (update a (ec (ec.symm picked)) (g.map ec))) cand)
        ((ec.symm picked,g)::revLog) (probes+sel.probes) = _
      simp only [hpick]
      simpa [List.append_assoc,Nat.add_assoc] using hr
    · have hpos := hs.probes_exact
      change sel.pos + reads ≤ M at hle
      omega

/-- The array walk emits precisely the specified transcript. From cursor
position `s.pos` it probes at most the remaining `M-s.pos` counters, over
the entire run. -/
theorem walk_refines {G : ArcGraph V E} (ec : E ≃o Fin M) (vc : V ≃ Fin N)
    {S : Finset E} {rows : Rows V E} {log : List (E × Option E)}
    (tr : DecodeTrace G S rows log) (tab : Vector (List (Option E)) N)
    (a : Vector ℕ M) (s : Cursor) (ht : ∀ v, tab[(vc v).val] = rows v)
    (ha : Rep ec S rows a) (hv : Valid M (ready a) s) :
    ∃ reads, walk G ec vc S.card tab a s = some (log,reads) ∧ s.pos + reads ≤ M := by
  simpa [walk] using walkAux_refines ec vc tr tab a s ht ha hv [] 0

/-- Build the row and counter tables, then run exactly one elimination per edge. -/
def run (G : ArcGraph V E) (ec : E ≃o Fin M) (vc : V ≃ Fin N) (rows : Rows V E) :=
  walk G ec vc M (Vector.ofFn fun v => rows (vc.symm v))
    (initCounters ec vc rows) ⟨0,none⟩

/-- For a complete decode trace, the executable output agrees at every
entry. The bound covers every forward scan across all `M` eliminations. -/
theorem run_eq [Fintype E] {G : ArcGraph V E} (ec : E ≃o Fin M) (vc : V ≃ Fin N)
    {rows : Rows V E} {log : List (E × Option E)} (tr : DecodeTrace G Finset.univ rows log) :
    ∃ reads ≤ M, run G ec vc rows = some (log,reads) := by
  have hcard : (Finset.univ : Finset E).card = M := by
    simpa using Fintype.card_congr ec.toEquiv
  obtain ⟨reads,he,hle⟩ := walk_refines ec vc tr (Vector.ofFn fun v => rows (vc.symm v))
    _ ⟨0,none⟩ (by simp) (initialize_rep ec vc rows) (valid_start _ _)
  exact ⟨reads,by simpa using hle,by simpa [run, hcard] using he⟩

/-- Materialize the parent map once, with one table write per transcript entry. -/
def parents (ec : E ≃o Fin M) (log : List (E × Option E)) : Vector (Option E) M :=
  log.reverse.foldl (fun table step => table.set (ec step.1).val step.2) (Vector.replicate M none)

theorem parents_get (ec : E ≃o Fin M) (log : List (E × Option E)) (e : E) :
    (parents ec log)[(ec e).val] = logParent log e := by
  induction log with
  | nil => simp [parents,logParent]
  | cons p tail ih =>
    obtain ⟨x,g⟩ := p
    by_cases h : x = e
    · subst x; simp [parents,logParent,List.foldl_append]
    · have ne : (ec x).val ≠ (ec e).val := fun eq => h (ec.injective (Fin.ext eq))
      simpa [parents,logParent,List.foldl_append,List.lookup_cons,ne,beq_eq_false_iff_ne.mpr (Ne.symm h)] using ih

/-- Lookups on the returned parent function use the materialized vector. -/
def runTree (G : ArcGraph V E) (ec : E ≃o Fin M) (vc : V ≃ Fin N) (rows : Rows V E) :
    Option ((E × (E → Option E)) × ℕ) := do
  let (log,reads) ← run G ec vc rows
  let root ← log.getLast?
  let table := parents ec log
  return ((root.1, fun f => table[(ec f).val]), reads)

/-- In particular the array implementation realizes the reference tree result on a
valid input. The scan bound includes every step used to produce that tree. -/
theorem runTree_eq [Fintype E] {G : ArcGraph V E} (ec : E ≃o Fin M) (vc : V ≃ Fin N)
    {rows : Rows V E} {log : List (E × Option E)} (tr : DecodeTrace G Finset.univ rows log) :
    ∃ reads ≤ M, runTree G ec vc rows =
      (Bidkhori.runTree G Finset.univ rows).map (fun tree => (tree,reads)) := by
  obtain ⟨n, hn, he⟩ := run_eq ec vc tr
  refine ⟨n,hn,?_⟩
  unfold runTree Bidkhori.runTree
  rw [he, tr.run_eq]
  cases e : log.getLast? <;> simp [e, parents_get]

end DeBruijn.Bidkhori.Fast
