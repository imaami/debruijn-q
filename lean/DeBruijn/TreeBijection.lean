module

public import DeBruijn.TreeArrayRows
public import DeBruijn.TreeEncode
public import DeBruijn.TreeSlots

/-!
# The arbitrary-root spanning-tree code

In the Bidkhori–Kishore correspondence, a completed transcript uniquely
determines its original queues and the resulting tree. Taking its edges in
the least-leaf order reconstructs those same queues. Applying the
correspondence to the redirected graphs gives the de Bruijn tree code.
-/

@[expose] public section

namespace DeBruijn.Bidkhori

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable {G : ArcGraph V E}

def lineRows (t : Σ f, G.LineTree f) : Rows V E :=
  writeRows G (parentLog t.2 (peel t.2 Finset.univ))

theorem lineRows_injective : Function.Injective (lineRows (G := G)) := by
  rintro ⟨f, T⟩ ⟨g, U⟩ hr
  have ht := trace_encode T Finset.univ
  have hu := trace_encode U Finset.univ
  change lineRows ⟨f,T⟩ = lineRows ⟨g,U⟩ at hr
  change DecodeTrace G Finset.univ (lineRows ⟨f,T⟩) _ at ht
  rw [hr] at ht
  have logs := ht.deterministic hu
  have hp : T.parent = U.parent := by
    funext e
    have hm : (e, T.parent e) ∈ parentLog T (peel T Finset.univ) := by
      apply List.mem_map_of_mem
      exact (peel_perm T _).mem_iff.mpr (by simp)
    rw [logs] at hm
    obtain ⟨e', _, eq⟩ := List.mem_map.mp hm
    obtain rfl := congrArg Prod.fst eq
    exact (congrArg Prod.snd eq).symm
  have hr' : f = g := by
    cases U.reaches f with
    | root => rfl
    | step h _ => rw [← hp, T.atRoot] at h; cases h
  subst g
  rw [ArcGraph.ParentTree.ext hp]

omit [Fintype V] [LinearOrder E] in
private theorem incoming (positive : ∀ v, 0 < G.indegree v) (v : V) :
    ∃ e, G.dst e = v := by
  obtain ⟨e, h⟩ := Finset.card_pos.mp (positive v)
  exact ⟨e, (Finset.mem_filter.mp h).2⟩

omit [Fintype V] in
theorem array_exists (positive : ∀ v, 0 < G.indegree v)
    (t : Σ f, G.LineTree f) :
    ∃ (T : G.InTree (G.dst t.1)) (x : G.FreeEntries G.indegree),
      arrayRows G (⟨G.dst t.1, T⟩,x) = lineRows t := by
  obtain ⟨base, valid⟩ := encode_residual t.2 (incoming positive)
  exact ⟨base, exists_entries_with_rows positive base _ valid⟩

theorem forward_spec (positive : ∀ v, 0 < G.indegree v) (a : G.TreeArray) :
    ∃ t : (Σ f, G.LineTree f), lineRows t = arrayRows G a ∧
      runTree G Finset.univ (arrayRows G a) = some (t.1, t.2.parent) := by
  obtain ⟨e, _⟩ := incoming positive a.1.1
  have edges : (Finset.univ : Finset E).Nonempty := ⟨e, Finset.mem_univ _⟩
  obtain ⟨f, T, log, tr, hp, run⟩ := (arrayRows_valid positive a).decode_tree_spec edges
  refine ⟨⟨f, T⟩, ?_, run⟩
  unfold lineRows
  rw [← tr.eq_parentLog_peel T hp]
  exact tr.writeRows_eq

def readLine (o : Option (E × (E → Option E)))
    (valid : ∃ t : (Σ f, G.LineTree f), o = some (t.1, t.2.parent)) : Σ f, G.LineTree f := by
  have ok : o.isSome := by obtain ⟨_, he⟩ := valid; simp [he]
  let z := o.get ok
  have tree : ∃ T : G.LineTree z.1, T.parent = z.2 := by
    obtain ⟨⟨f,T⟩, ho⟩ := valid
    subst o
    exact ⟨T, rfl⟩
  exact ⟨z.1, {
    parent := z.2
    atRoot := by obtain ⟨T, he⟩ := tree; rw [← he]; exact T.atRoot
    source := by obtain ⟨T, he⟩ := tree; rw [← he]; exact fun hp => T.source hp
    reaches := by obtain ⟨T, he⟩ := tree; rw [← he]; exact T.reaches }⟩

omit [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E] in
private theorem readLine_eq (t : Σ f, G.LineTree f) (valid) :
    readLine (some (t.1, t.2.parent)) valid = t := by
  rcases t with ⟨f, T⟩
  rfl

def decodeArray (positive : ∀ v, 0 < G.indegree v) (a : G.TreeArray) :
    Σ f, G.LineTree f :=
  readLine (runTree G Finset.univ (arrayRows G a))
    (by obtain ⟨t, _, hr⟩ := forward_spec positive a; exact ⟨t, hr⟩)

theorem decodeArray_rows (positive : ∀ v, 0 < G.indegree v) (a : G.TreeArray) :
    lineRows (decodeArray positive a) = arrayRows G a := by
  obtain ⟨t, hrows, hr⟩ := forward_spec positive a
  unfold decodeArray
  simp only [hr, readLine_eq]
  exact hrows

/-- The unrestricted Bidkhori–Kishore correspondence for a finite directed
multigraph of positive indegree. The forward function runs the least-ready
rule; the inverse peels the line tree and reads its queues. -/
def treeArrayEquiv (G : ArcGraph V E) (positive : ∀ v, 0 < G.indegree v) :
    G.TreeArray ≃ (Σ f, G.LineTree f) where
  toFun := decodeArray positive
  invFun t := readRows (G.dst t.1) (lineRows t) (array_exists positive t)
  left_inv a := arrayRows_injective ((readRows_correct _ _ _).trans (decodeArray_rows positive a))
  right_inv _ := lineRows_injective ((decodeArray_rows positive _).trans (readRows_correct _ _ _))

theorem treeArrayEquiv_runTree (G : ArcGraph V E) (positive : ∀ v, 0 < G.indegree v)
    (a : G.TreeArray) : runTree G Finset.univ (arrayRows G a) =
      some ((treeArrayEquiv G positive a).1, (treeArrayEquiv G positive a).2.parent) := by
  obtain ⟨t, hrow, hr⟩ := forward_spec positive a
  have he : treeArrayEquiv G positive a = t := by
    apply lineRows_injective
    exact (decodeArray_rows positive a).trans hrow.symm
  rw [he]; exact hr

/-- The inverse queues are the parents grouped by destination in least-leaf order. -/
theorem treeArrayEquiv_inverse_rows (G : ArcGraph V E) (positive : ∀ v, 0 < G.indegree v)
    (f : E) (T : G.LineTree f) : arrayRows G ((treeArrayEquiv G positive).symm ⟨f,T⟩) =
      writeRows G (parentLog T (peel T Finset.univ)) :=
  readRows_correct _ _ (array_exists positive ⟨f,T⟩)

end DeBruijn.Bidkhori

namespace DeBruijn.TreeCoding

/-- Bijection between words of the exact input length and spanning in-trees
of the de Bruijn graph at any prescribed root. -/
def spanningTreeCode {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (r : Fin m → Fin k) :
    (Fin (budget k m) → Fin k) ≃ (deBruijnGraph (Fin k) m).InTree r :=
  codeOfTreeArrayEquiv hk (fun j e => by
    letI : LinearOrder (Fin (j+1) → Fin k) := LinearOrder.lift' wordNumber
      wordNumber.injective
    exact Bidkhori.treeArrayEquiv _ (ArcGraph.redirect_positive_indegree _ e
      (fun v => by rw [stage_indegree]; omega) (by rw [stage_indegree]; exact hk))) m r

end DeBruijn.TreeCoding
