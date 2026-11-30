module

public import DeBruijn.Blocks

/-! # Cutting a rainbow path from a Hamiltonian cycle decomposition (Lemma 16) -/

@[expose] public section

namespace DeBruijn

/-- Reduce a position in two consecutive copies of a cycle to one copy. -/
def cycleWrap (k i : ℕ) : ℕ := if i < k then i else i - k

theorem cycleWrap_lt {k i : ℕ} (hi : i < 2 * k) : cycleWrap k i < k := by
  unfold cycleWrap
  split <;> omega

theorem cycleWrap_succ {k i : ℕ} (hi : i + 1 < 2 * k) :
    cycleWrap k (i + 1) = cycleWrap k (cycleWrap k i + 1) := by
  unfold cycleWrap
  split_ifs <;> omega

/-- Data of a path whose successive arcs cut different Hamiltonian cycles. Indices outside
the indicated ranges are immaterial. The position `cut i` is the tail of the deleted arc. -/
structure RainbowPath (k : ℕ) (α : Type*) where
  cycle : ℕ → ℕ → α
  path : ℕ → α
  colour : ℕ → ℕ
  cut : ℕ → ℕ
  path_inj : ∀ i < k, ∀ j < k, path i = path j → i = j
  colour_lt : ∀ i, i + 1 < k → colour i + 1 < k
  cut_lt : ∀ i, i + 1 < k → cut i < k
  colour_inj : ∀ i j, i + 1 < k → j + 1 < k → colour i = colour j → i = j
  cycle_inj : ∀ c, c + 1 < k → ∀ i < k, ∀ j < k, cycle c i = cycle c j → i = j
  arc_inj : ∀ c d, c + 1 < k → d + 1 < k → ∀ i < k, ∀ j < k,
    cycle c i = cycle d j →
    cycle c (cycleWrap k (i + 1)) = cycle d (cycleWrap k (j + 1)) → c = d ∧ i = j
  cut_src : ∀ i, i + 1 < k → path i = cycle (colour i) (cut i)
  cut_dst : ∀ i, i + 1 < k → path (i + 1) = cycle (colour i) (cycleWrap k (cut i + 1))

namespace RainbowPath

variable {k : ℕ} {α : Type*} (w : RainbowPath k α)

/-- Row zero is the rainbow path; row `q > 0` traverses a cycle starting just after its cut. -/
def blocks (q r : ℕ) : α :=
  if q = 0 then w.path r else
    let i := k - 1 - q
    w.cycle (w.colour i) (cycleWrap k (w.cut i + 1 + r))

private theorem first {q : ℕ} (hq : q < k) (h : 0 < q) :
    w.blocks q 0 = w.path ((k - 1 - q) + 1) := by
  simpa [blocks, Nat.ne_of_gt h] using (w.cut_dst (k - 1 - q) (by omega)).symm

/-- A positive row ends at the source of its removed rainbow arc. -/
theorem blocks_last {q : ℕ} (hq : q < k) (h : 0 < q) :
    w.blocks q (k - 1) = w.path (k - 1 - q) := by
  let i := k - 1 - q
  have hi : i + 1 < k := by dsimp [i]; omega
  have hd := w.cut_lt i hi
  have he : cycleWrap k (w.cut i + 1 + (k - 1)) = w.cut i := by
    unfold cycleWrap
    split <;> omega
  change (if q = 0 then _ else w.cycle (w.colour i) _) = w.path i
  rw [ite_eq_right (by omega), he, ← w.cut_src i hi]

/-- The original path, followed by the cut cycles in reverse order of their cuts, is a chain. -/
theorem isBlockChain (hk : 2 ≤ k) : IsBlockChain k w.blocks := by
  constructor
  · intro q hq r hr s hs h
    by_cases hz : q = 0
    · simp only [blocks, hz, ite_eq_left] at h
      exact w.path_inj r hr s hs h
    · let i := k - 1 - q
      have hi : i + 1 < k := by dsimp [i]; omega
      have hd := w.cut_lt i hi
      simp only [blocks, hz, ite_false] at h
      have hpos := w.cycle_inj (w.colour i) (w.colour_lt i hi)
        _ (cycleWrap_lt (by omega : w.cut i + 1 + r < 2*k))
        _ (cycleWrap_lt (by omega : w.cut i + 1 + s < 2*k)) h
      unfold cycleWrap at hpos
      split_ifs at hpos <;> omega
  · intro q hq
    by_cases h : q + 1 < k
    · rw [Nat.mod_eq_of_lt h, w.first h (by omega)]
      by_cases hz : q = 0
      · subst q
        simp only [blocks, ite_eq_left]
        congr 1; omega
      · rw [w.blocks_last hq (by omega)]
        congr 1; omega
    · have hq' : q + 1 = k := by omega
      rw [hq', Nat.mod_self, w.blocks_last hq (by omega)]
      simp only [blocks, ite_eq_left]
      congr 1; omega
  · intro q hq q' hq' r s hr hs hsrc hdst
    -- Name each traversed arc by its original cycle and its position in that cycle.
    let row := fun q r => if q = 0 then r else k - 1 - q
    let pos := fun q r => if q = 0 then w.cut r else cycleWrap k (w.cut (k - 1 - q) + 1 + r)
    have row_lt : ∀ q r, q < k → r + 1 < k → row q r + 1 < k := by
      intro a b ha hb; dsimp [row]; split <;> omega
    have repr : ∀ q r, q < k → r + 1 < k →
        pos q r < k ∧
        w.blocks q r = w.cycle (w.colour (row q r)) (pos q r) ∧
        w.blocks q (r+1) = w.cycle (w.colour (row q r)) (cycleWrap k (pos q r + 1)) := by
      intro a b ha hb
      by_cases hz : a = 0
      · simp only [blocks, row, pos, hz, ite_eq_left]
        exact ⟨w.cut_lt b hb, w.cut_src b hb, w.cut_dst b hb⟩
      · simp only [blocks, row, pos, hz, ite_false]
        have hd := w.cut_lt (k - 1 - a) (by omega)
        refine ⟨cycleWrap_lt (by omega), True.intro, ?_⟩
        rw [← cycleWrap_succ (by omega)]
        ac_rfl
    obtain ⟨hp, ha, hb⟩ := repr q r hq hr
    obtain ⟨hp', ha', hb'⟩ := repr q' s hq' hs
    have hi := row_lt q r hq hr
    have hj := row_lt q' s hq' hs
    obtain ⟨hc, he⟩ := w.arc_inj _ _ (w.colour_lt _ hi) (w.colour_lt _ hj) _ hp _ hp'
      (ha.symm.trans (hsrc.trans ha')) (hb.symm.trans (hdst.trans hb'))
    have hij := w.colour_inj _ _ hi hj hc
    by_cases hz : q = 0 <;> by_cases hz' : q' = 0 <;>
      simp only [row, pos, hz, hz', ite_eq_left, ite_false] at hij he
    · exact ⟨by omega, hij⟩
    · rw [hij] at he
      have hd := w.cut_lt (k - 1 - q') (by omega)
      unfold cycleWrap at he
      split_ifs at he <;> omega
    · rw [← hij] at he
      have hd := w.cut_lt (k - 1 - q) (by omega)
      unfold cycleWrap at he
      split_ifs at he <;> omega
    · have hqq : q = q' := by omega
      subst q'
      have hd := w.cut_lt (k - 1 - q) (by omega)
      unfold cycleWrap at he
      split_ifs at he <;> constructor <;> omega

end RainbowPath
end DeBruijn
