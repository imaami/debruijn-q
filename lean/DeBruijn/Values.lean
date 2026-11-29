module

public import DeBruijn.LowerBound

/-!
# Special cases and the table of `D k n` (Section 3 of the paper)

* `D_two`: `D 2 n = C(n-1,⌊n/2⌋) + ⌊n/2⌋`, and with it the binary case of Theorem 1
  (`max_discrepancy_binary`), which is the second half of Conjecture 5.5 of Gabrić and Sawada;
* `D_one`, `D_order_two`: `D k 1 = 1` and `D k 2 = k`;
* the table of the values of `D k n` for `2 ≤ k ≤ 6` and `1 ≤ n ≤ 8` that is printed at the
  beginning of Section 3.
-/

@[expose] public section

namespace DeBruijn

open Finset

/-- For `k = 2` only the term `t = n` of the sum remains, because `0^0 = 1`. -/
theorem D_two (n : ℕ) (hn : 1 ≤ n) : D 2 n = (n - 1).choose (n / 2) + n / 2 := by
  unfold D
  congr 1
  rw [sum_eq_single n]
  · simp
  · intro t ht htn
    rw [mem_Icc] at ht
    have h : n - t ≠ 0 := by omega
    simp [h]
  · intro h
    exact absurd (mem_Icc.mpr ⟨hn, le_rfl⟩) h

theorem D_one (k : ℕ) : D k 1 = 1 := by
  simp [D]

theorem D_order_two (k : ℕ) (hk : 2 ≤ k) : D k 2 = k := by
  have h : Icc 1 2 = {1, 2} := by decide
  simp [D, h]
  omega

/-- **Theorem 1 for the binary alphabet.** The largest discrepancy of a binary de Bruijn
sequence of order `n` is `C(n-1,⌊n/2⌋) + ⌊n/2⌋`. This is the second half of Conjecture 5.5 of
Gabrić and Sawada, which says that this number is the largest possible discrepancy. -/
theorem max_discrepancy_binary (n : ℕ) (hn : 1 ≤ n) :
    (∀ x : CyclicWord (Fin 2) (2 ^ n), x.IsDeBruijn n →
        x.disc ≤ (n - 1).choose (n / 2) + n / 2) ∧
      ∃ x : CyclicWord (Fin 2) (2 ^ n), x.IsDeBruijn n ∧
        x.disc = (n - 1).choose (n / 2) + n / 2 := by
  rw [← D_two n hn]
  exact max_discrepancy 2 n le_rfl hn

/-! The table of Section 3: the rows are `k = 2, …, 6`, the columns `n = 1, …, 8`. -/

example : (List.range 8).map (fun n => D 2 (n + 1)) = [1, 2, 3, 5, 8, 13, 23, 39] := by decide

example : (List.range 8).map (fun n => D 3 (n + 1)) = [1, 3, 6, 15, 37, 99, 270, 754] := by
  decide

example : (List.range 8).map (fun n => D 4 (n + 1)) = [1, 4, 11, 37, 128, 465, 1719, 6439] := by
  decide

example : (List.range 8).map (fun n => D 5 (n + 1)) =
    [1, 5, 18, 77, 341, 1561, 7250, 34020] := by decide

example : (List.range 8).map (fun n => D 6 (n + 1)) =
    [1, 6, 27, 141, 760, 4197, 23463, 132343] := by decide

end DeBruijn
