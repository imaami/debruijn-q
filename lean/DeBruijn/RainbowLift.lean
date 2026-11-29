module

public import DeBruijn.Lift
public import DeBruijn.Rainbow

/-! # Lifting a cut-cycle chain with a second rainbow path (Section 4.5) -/

@[expose] public section

namespace DeBruijn.RainbowPath

variable {k : ℕ} {α : Type*}

private theorem eq_of_fin_eq [NeZero k] {a b : ℕ} (ha : a < k) (hb : b < k)
    (h : Fin.ofNat k a = Fin.ofNat k b) : a = b := by
  have he : a % k = b % k := congrArg Fin.val h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he

/-- Change from bounded natural-number labels to the finite alphabet on which
the original discrepancy theorems are stated. -/
def finite [NeZero k] (w : RainbowPath k ℕ)
    (pathBound : ∀ i < k, w.path i < k)
    (cycleBound : ∀ c, c+1 < k → ∀ p < k, w.cycle c p < k) : RainbowPath k (Fin k) where
  cycle c p := Fin.ofNat k (w.cycle c p)
  path i := Fin.ofNat k (w.path i)
  colour := w.colour
  cut := w.cut
  path_inj _ hi _ hj he := by
    exact w.path_inj _ hi _ hj (eq_of_fin_eq (pathBound _ hi) (pathBound _ hj) he)
  colour_lt := w.colour_lt
  cut_lt := w.cut_lt
  colour_inj := w.colour_inj
  cycle_inj c hc _ hi _ hj he := by
    exact w.cycle_inj c hc _ hi _ hj
      (eq_of_fin_eq (cycleBound _ hc _ hi) (cycleBound _ hc _ hj) he)
  arc_inj c d hc hd i hi j hj h h' := by
    have wrap {a : ℕ} (ha : a < k) : cycleWrap k (a+1) < k := by
      unfold cycleWrap; split <;> omega
    exact w.arc_inj c d hc hd i hi j hj
      (eq_of_fin_eq (cycleBound _ hc _ hi) (cycleBound _ hd _ hj) h)
      (eq_of_fin_eq (cycleBound _ hc _ (wrap hi)) (cycleBound _ hd _ (wrap hj)) h')
  cut_src i hi := congrArg _ (w.cut_src i hi)
  cut_dst i hi := congrArg _ (w.cut_dst i hi)

/-- Every cycle colour appears once among the path edges. -/
theorem colour_surj (w : RainbowPath k α) {c : ℕ} (hc : c+1 < k) :
    ∃ i, i+1 < k ∧ w.colour i = c := by
  let f : Fin (k-1) → Fin (k-1) := fun i =>
    ⟨w.colour i, by have := w.colour_lt i (by have := i.isLt; omega); omega⟩
  have h : Function.Injective f := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (w.colour_inj i j (by omega) (by omega) (congrArg Fin.val he))
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp h) ⟨c, by omega⟩
  exact ⟨i, by have := i.isLt; omega, congrArg Fin.val hi⟩

/-- A cycle position other than its cut is the tail of an internal edge in the cut row. -/
theorem remaining_arc (w : RainbowPath k α) {q p : ℕ} (hq : 0 < q) (hq' : q < k)
    (hp : p < k) (hne : p ≠ w.cut (k-1-q)) :
    ∃ r, r+1 < k ∧ w.blocks q r = w.cycle (w.colour (k-1-q)) p ∧
      w.blocks q (r+1) = w.cycle (w.colour (k-1-q)) (cycleWrap k (p+1)) := by
  let c := w.cut (k-1-q)
  have hc : c < k := w.cut_lt _ (by omega)
  let r := if c < p then p-c-1 else k+p-c-1
  have hr : r+1 < k := by dsimp [r, c] at *; split <;> omega
  have hw : cycleWrap k (c+1+r) = p := by
    dsimp [cycleWrap,r,c] at *
    split_ifs <;> omega
  refine ⟨r, hr, ?_, ?_⟩
  · simp only [blocks, Nat.ne_of_gt hq, ite_false]
    exact congrArg (w.cycle (w.colour (k-1-q))) hw
  · simp only [blocks, Nat.ne_of_gt hq, ite_false]
    congr 1
    change cycleWrap k (c+1+(r+1)) = cycleWrap k (p+1)
    rw [← Nat.add_assoc, cycleWrap_succ (by omega), hw]

/-- Two paths share no directed edge. -/
def ArcDisjoint (k : ℕ) (p p' : ℕ → α) : Prop :=
  ∀ i j, i+1 < k → j+1 < k → p i = p' j → p (i+1) ≠ p' (j+1)

theorem ArcDisjoint.finite [NeZero k] {p q : ℕ → ℕ} (h : ArcDisjoint k p q)
    (hp : ∀ i < k, p i < k) (hq : ∀ i < k, q i < k) :
    ArcDisjoint k (fun i => Fin.ofNat k (p i)) (fun i => Fin.ofNat k (q i)) := by
  intro i j hi hj he he'
  exact h i j hi hj (eq_of_fin_eq (hp _ (by omega)) (hq _ (by omega)) he)
    (eq_of_fin_eq (hp _ hi) (hq _ hj) he')

/-- Equal arcs in a common cycle decomposition have both the same cut position
and the same colour. -/
theorem disjoint_of_cuts (w v : RainbowPath k α) (hc : v.cycle = w.cycle)
    (hne : ∀ i j, i+1 < k → j+1 < k → w.cut i = v.cut j → w.colour i ≠ v.colour j) :
    ArcDisjoint k w.path v.path := by
  intro i j hi hj hs hd
  have src := (w.cut_src i hi).symm.trans (hs.trans (v.cut_src j hj))
  have dst := (w.cut_dst i hi).symm.trans (hd.trans (v.cut_dst j hj))
  rw [hc] at src dst
  obtain ⟨h1, h2⟩ := w.arc_inj _ _ (w.colour_lt i hi) (v.colour_lt j hj)
    _ (w.cut_lt i hi) _ (v.cut_lt j hj) src dst
  exact hne i j hi hj h2 h1

/-- If two rainbow paths in the same cycle decomposition are disjoint,
every edge of the second occurs in one of the cut cycles. -/
noncomputable def transversal (w v : RainbowPath k α) (hk : 2 ≤ k) (hc : v.cycle = w.cycle)
    (hd : ArcDisjoint k w.path v.path) (hend : v.path (k-1) = w.path (k-1)) :
    ChainLift.Transversal k w.blocks v.path := by
  apply ChainLift.Transversal.ofHits (w.isBlockChain hk) v.path_inj
  · simpa [blocks] using hend
  intro q hq hq'
  let j := k-1-q
  have hj : j+1 < k := by dsimp [j]; omega
  obtain ⟨i,hi,hi'⟩ := v.colour_surj (w.colour_lt j hj)
  have src := v.cut_src i hi
  have dst := v.cut_dst i hi
  rw [hc, hi'] at src dst
  have hne : v.cut i ≠ w.cut j := by
    intro he
    rw [he, ← w.cut_src j hj] at src
    rw [he, ← w.cut_dst j hj] at dst
    exact hd j i hj hi src.symm dst.symm
  obtain ⟨r,hr,h1,h2⟩ := w.remaining_arc hq hq' (v.cut_lt i hi) hne
  exact ⟨i, r, hi, hr, h1.trans src.symm, h2.trans dst.symm⟩

end DeBruijn.RainbowPath
