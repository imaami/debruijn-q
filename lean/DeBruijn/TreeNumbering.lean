module

public import DeBruijn.TreeStage
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Word addresses used by the tree sampler

The first symbol is the most significant digit, matching `tower_root` in
`uniform_tree.py`. Once the current vertex count is known, splitting,
extending or redirecting a word takes a fixed number of arithmetic operations.
-/

@[expose] public section

namespace DeBruijn.TreeCoding

variable {k j : ℕ}

/-- Most-significant-symbol-first base-`k` representation. -/
def wordNumber : (Fin j → Fin k) ≃ Fin (k ^ j) :=
  (Equiv.mk (fun w i => w i.rev) (fun w i => w i.rev)
    (fun w => funext fun i => congrArg w i.rev_rev)
    (fun w => funext fun i => congrArg w i.rev_rev)).trans finFunctionFinEquiv

private theorem wordNumber_val (w : Fin j → Fin k) :
    (wordNumber w).val = ∑ i : Fin j, (w i.rev).val * k ^ i.val :=
  finFunctionFinEquiv_apply _

theorem wordNumber_prefix_digit (w : Fin (j + 1) → Fin k) :
    (wordNumber w).val = (wordNumber (Fin.init w)).val * k + (w (Fin.last j)).val := by
  rw [wordNumber_val, Fin.sum_univ_succ, wordNumber_val, Finset.sum_mul]
  simp [Fin.rev_succ, Fin.init, pow_succ, Nat.mul_assoc, Nat.add_comm]

theorem wordNumber_digit_suffix (w : Fin (j + 1) → Fin k) :
    (wordNumber w).val = (w 0).val * (k ^ j) + (wordNumber (Fin.tail w)).val := by
  rw [wordNumber_val, Fin.sum_univ_castSucc, wordNumber_val]
  simp [Fin.rev_castSucc, Fin.tail, Nat.add_comm]

/-- Division and remainder give the two endpoint addresses. -/
theorem numbered_endpoints (hk : 0 < k) (w : Fin (j + 1) → Fin k) :
    (wordNumber ((deBruijnGraph (Fin k) j).src w)).val = (wordNumber w).val / k ∧
    (wordNumber ((deBruijnGraph (Fin k) j).dst w)).val = (wordNumber w).val % (k ^ j) := by
  constructor
  · rw [wordNumber_prefix_digit]
    rw [Nat.add_comm (_ * k) _, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (w (Fin.last j)).isLt, Nat.zero_add]
    rfl
  · rw [wordNumber_digit_suffix]
    simp [deBruijnGraph, Nat.mod_eq_of_lt (wordNumber (Fin.tail w)).isLt]

/-- Appending the input or parent letter advances the current root or forms
an outgoing edge with one multiply and one add. -/
theorem numbered_append (v : Fin j → Fin k) (a : Fin k) :
    (wordNumber (Fin.snoc v a)).val = (wordNumber v).val * k + a.val := by
  rw [wordNumber_prefix_digit]
  simp

/-- Keep the addresses of the original vertices and place the new sink last. -/
def redirectNumber : Option (Fin j → Fin k) ≃ Fin (k ^ j + 1) :=
  (wordNumber.optionCongr).trans (finSuccEquiv' (Fin.last _)).symm

@[simp] theorem redirectNumber_none :
    (redirectNumber (k := k) (j := j) none).val = k ^ j := by
  simp [redirectNumber]

@[simp] theorem redirectNumber_some (v : Fin j → Fin k) :
    (redirectNumber (some v)).val = (wordNumber v).val := by
  simp [redirectNumber]

/-- The redirected graph uses the same source arithmetic. Only the selected root
edge changes its destination, which is the address immediately after the original vertices. -/
theorem numbered_redirect (hk : 0 < k) (r w : Fin (j + 1) → Fin k) :
    let G := (deBruijnGraph (Fin k) j).redirect r
    (redirectNumber (G.src w)).val = (wordNumber w).val / k ∧
    (redirectNumber (G.dst w)).val =
      if wordNumber w = wordNumber r then k ^ j else (wordNumber w).val % k ^ j := by
  obtain ⟨src,dst⟩ := numbered_endpoints hk w
  constructor
  · simpa using src
  · by_cases he : w = r
    · subst w
      simp
    · simp [ArcGraph.redirect_miss _ _ he, he, dst]

/-- Reading the last digit of an edge recovers its parent letter for the next stage. -/
theorem numbered_last (w : Fin (j + 1) → Fin k) :
    (w (Fin.last j)).val = (wordNumber w).val % k := by
  rw [wordNumber_prefix_digit, Nat.add_comm (_ * k) _, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (w (Fin.last j)).isLt]

/-- Width of a free row. The redirected edge costs its destination one slot. -/
def rowSize (k : ℕ) {n : ℕ} (target row : Fin n) : ℕ :=
  k - (if row = target then 1 else 0) - 1

/-- Address of the first free symbol for this row, after omitting the slot at the
end of the redirected edge's destination row. -/
def rowOffset (k target row : ℕ) : ℕ := row * (k - 1) - (if target < row then 1 else 0)

private theorem missingSlot {n : ℕ} (target row : Fin n) :
    (∑ i : Fin row.val, (if Fin.castLE row.isLt.le i = target then 1 else 0 : ℕ)) =
      if target < row then 1 else 0 := by
  by_cases h : target < row
  · let i₀ : Fin row.val := ⟨target.val, h⟩
    have test (i : Fin row.val) : Fin.castLE row.isLt.le i = target ↔ i = i₀ := by
      simp [Fin.ext_iff, i₀]
    simp [test, h]
  · have no (i : Fin row.val) : Fin.castLE row.isLt.le i ≠ target := by
      intro he
      have hit := congrArg Fin.val he
      exact h (show target.val < row.val from hit ▸ i.isLt)
    simp [no, h]

/-- The dependent row concatenation used by the sampler reduces to a constant-time
address calculation; no prefix sum needs to be evaluated. -/
theorem numbered_slot (hk : 2 ≤ k) {n : ℕ} (target row : Fin n)
    (s : Fin (rowSize k target row)) :
    (finSigmaFinEquiv (n := rowSize k target) ⟨row,s⟩).val =
      rowOffset k target.val row.val + s.val := by
  rw [finSigmaFinEquiv_apply]
  apply congrArg (· + s.val)
  have width (i : Fin row.val) : rowSize k target (Fin.castLE row.isLt.le i) +
      (if Fin.castLE row.isLt.le i = target then 1 else 0) = k - 1 := by
    unfold rowSize
    split <;> omega
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => width i)
  rw [Finset.sum_add_distrib, missingSlot] at total
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  change _ = rowOffset k target.val row.val
  unfold rowOffset
  change _ + (if target.val < row.val then 1 else 0) = _ at total
  change (∑ i : Fin row.val, rowSize k target (Fin.castLE row.isLt.le i)) = row.val * (k-1) - _
  exact Nat.eq_sub_of_add_eq total

/-- The positions after the one omitted free entry shift by one. Ordinary division
and remainder invert the same packed address. -/
theorem slot_unpack (hk : 2 ≤ k) {n : ℕ} (target row : Fin n)
    (s : Fin (rowSize k target row)) :
    let packed := rowOffset k target.val row.val + s.val
    let cut := target.val * (k - 1) + (k - 2)
    let full := packed + (if cut ≤ packed then 1 else 0)
    full / (k - 1) = row.val ∧ full % (k - 1) = s.val := by
  have hd : 0 < k - 1 := by omega
  have hs : s.val < k - 1 := by
    have h := s.isLt
    unfold rowSize at h
    split at h <;> omega
  have full : rowOffset k target.val row.val + s.val +
      (if target.val * (k-1) + (k-2) ≤ rowOffset k target.val row.val + s.val then 1 else 0)
        = s.val + row.val * (k-1) := by
    rcases lt_trichotomy row.val target.val with before | eq | after
    · have lt := Nat.mul_le_mul_right (k-1) (Nat.succ_le_of_lt before)
      simp only [Nat.succ_mul] at lt
      simp only [rowOffset, ite_eq_right (not_lt_of_gt before)]
      split <;> omega
    · have same : row = target := Fin.ext eq
      have hspec : s.val < k - 2 := by simpa [rowSize, same, Nat.sub_sub] using s.isLt
      simp only [rowOffset, eq, lt_irrefl, ite_false, Nat.sub_zero]
      split <;> omega
    · have lt := Nat.mul_le_mul_right (k-1) (Nat.succ_le_of_lt after)
      simp only [Nat.succ_mul] at lt
      simp only [rowOffset, ite_eq_left after]
      split <;> omega
  dsimp only
  rw [full, Nat.add_mul_div_right _ _ hd, Nat.add_mul_mod_self_right]
  simp [Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs]

/-- Capacity and the one-past-the-end cursor fit in a word below `k * V` even
on the final stage. The same bound covers every slot index, parent edge ID and count. -/
theorem stage_word_bound {m : ℕ} (hk : 2 ≤ k) (hj : j ≤ m) {x : ℕ} (hx : x ≤ k ^ j) :
    x < k * k ^ m := by
  have hv : 0 < k ^ m := Nat.pow_pos (by omega)
  have hjm : k ^ j ≤ k ^ m := Nat.pow_le_pow_right (by omega) hj
  exact hx.trans_lt (hjm.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right (show 1 < k by omega) hv))

end DeBruijn.TreeCoding
