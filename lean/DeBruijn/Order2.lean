module

public import DeBruijn.SmallCases

/-!
# Theorem 2: the least discrepancy at order 2 (Section 4 of the paper)

For alphabets of size `k ≥ 2`, Theorem 2 (`thm:order2`) identifies `minDisc2 k` as the least
discrepancy. Its value is `3` for `k = 3` and `k = 4`, and `2` otherwise.

`min_discrepancy_order_two_of_chain` is Theorem 2 for one `k`, under the hypothesis that there
is a chain on `k` symbols if `k ≥ 6`. For `k ≤ 10` all chains needed are certified below
(`min_discrepancy_order_two_le_ten`): these are the finite cases of Section 4.7 together with the first Walecki construction.
-/

@[expose] public section

namespace DeBruijn

/-- For `k ≥ 2`, the least discrepancy of a `k`-ary de Bruijn sequence of order `2` (Theorem 2). -/
def minDisc2 (k : ℕ) : ℕ := if k = 3 ∨ k = 4 then 3 else 2

/-- **Theorem 2** (`thm:order2`) for one `k`, given a chain on `k` symbols if `k ≥ 6`: the
least discrepancy of a `k`-ary de Bruijn sequence of order `2` is `2` for `k = 2` and for
`k ≥ 5`, and `3` for `k = 3` and `k = 4`. -/
theorem min_discrepancy_order_two_of_chain (k : ℕ) (hk : 2 ≤ k)
    (hchain : 6 ≤ k → ∃ ps : List (List (Fin k)), IsPathChain ps) :
    (∀ x : CyclicWord (Fin k) (k ^ 2), x.IsDeBruijn 2 → minDisc2 k ≤ x.disc) ∧
      ∃ x : CyclicWord (Fin k) (k ^ 2), x.IsDeBruijn 2 ∧ x.disc = minDisc2 k := by
  have : NeZero (k ^ 2) := ⟨pow_ne_zero _ (by omega)⟩
  have hlow : ∀ x : CyclicWord (Fin k) (k ^ 2), x.IsDeBruijn 2 → 2 ≤ x.disc := fun x hx =>
    hx.le_disc (by rw [Fintype.card_fin]; exact hk)
  obtain rfl | rfl | rfl | rfl | h6 : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k := by omega
  · exact ⟨hlow, exists_disc_two_2⟩
  · refine ⟨fun x hx => ?_, exists_disc_three_3⟩
    by_contra h
    have h3 : minDisc2 3 = 3 := rfl
    rw [h3] at h
    exact not_exists_disc_le_two_3 ⟨x, hx, by omega⟩
  · refine ⟨fun x hx => ?_, exists_disc_three_4⟩
    by_contra h
    have h4 : minDisc2 4 = 3 := rfl
    rw [h4] at h
    exact not_exists_disc_le_two_4 ⟨x, hx, by omega⟩
  · exact ⟨hlow, exists_disc_two_5⟩
  · have h2 : minDisc2 k = 2 := by
      unfold minDisc2
      rw [ite_eq_right]
      omega
    rw [h2]
    obtain ⟨ps, hps⟩ := hchain h6
    exact ⟨hlow, exists_disc_two_of_chain hk hps⟩

/-- **Theorem 2** for every alphabet size from 2 through 10. -/
theorem min_discrepancy_order_two_le_ten (k : ℕ) (hk : 2 ≤ k) (hk10 : k ≤ 10) :
    (∀ x : CyclicWord (Fin k) (k ^ 2), x.IsDeBruijn 2 → minDisc2 k ≤ x.disc) ∧
      ∃ x : CyclicWord (Fin k) (k ^ 2), x.IsDeBruijn 2 ∧ x.disc = minDisc2 k := by
  refine min_discrepancy_order_two_of_chain k hk fun h6 => ?_
  obtain rfl | rfl | rfl | rfl | rfl : k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  · exact ⟨_, isPathChain_chain6⟩
  · exact ⟨_, isPathChain_chain7⟩
  · exact ⟨_, isPathChain_chain8⟩
  · exact ⟨_, isPathChain_chain9⟩
  · exact ⟨_, isPathChain_chain10⟩

/-- Original small-case interface, retained for users of the formalization branch. -/
theorem min_discrepancy_order_two_small (k : ℕ) (hk : 2 ≤ k) (hk10 : k ≤ 10) (_hk7 : k ≠ 7) :
    (∀ x : CyclicWord (Fin k) (k ^ 2), x.IsDeBruijn 2 → minDisc2 k ≤ x.disc) ∧
      ∃ x : CyclicWord (Fin k) (k ^ 2), x.IsDeBruijn 2 ∧ x.disc = minDisc2 k :=
  min_discrepancy_order_two_le_ten k hk hk10

end DeBruijn
