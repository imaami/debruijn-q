module

public import DeBruijn.ChainRows
public import DeBruijn.DoubleRainbow
public import DeBruijn.Order2
public import DeBruijn.Sandved

/-! # Existence of chains for every order at least six and Theorem 2 -/

@[expose] public section

namespace DeBruijn

/-- A type 1 serially balanced sequence of index 1 exists for every order `k ≥ 6`. -/
theorem exists_pathChain (k : ℕ) (hk : 6 ≤ k) :
    ∃ ps : List (List (Fin k)), IsPathChain ps := by
  have fromBlocks {k : ℕ} (hk : 0 < k)
      (h : ∃ P : ℕ → ℕ → Fin k, IsBlockChain k P) :
      ∃ ps : List (List (Fin k)), IsPathChain ps := by
    obtain ⟨P, hc⟩ := h
    exact hc.exists_pathChain hk
  -- The first and second lifts start at 12 and 13. The two smaller orders
  -- of the same residues are the printed chains.
  by_cases h8 : k = 8
  · subst k; exact ⟨_, isPathChain_chain8⟩
  by_cases h9 : k = 9
  · subst k; exact ⟨_, isPathChain_chain9⟩
  obtain ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, rfl⟩ | ⟨t, ht, rfl⟩ :
      (∃ t, 2 ≤ t ∧ k = 4*t+4) ∨ (∃ t, 2 ≤ t ∧ k = 4*t+5) ∨
      (∃ t, k = 4*t+2) ∨ (∃ t, 1 ≤ t ∧ k = 4*t+3) := by
    rcases (show k%4 = 0 ∨ k%4 = 1 ∨ k%4 = 2 ∨ k%4 = 3 by omega) with h | h | h | h
    · exact Or.inl ⟨k/4-1, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨k/4-1, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k/4, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨k/4, by omega, by omega⟩))
  · exact fromBlocks (by omega) (Walecki.exists_block_chain_zero_mod_four t ht)
  · exact fromBlocks (by omega) (Walecki.exists_block_chain_one_mod_four t ht)
  · exact (Sandved.isBlockChain t).exists_pathChain (by omega)
  · exact fromBlocks (by omega) (Walecki.exists_block_chain_three_mod_four t ht)

/-- **Theorem 2.** For every alphabet with at least two symbols, the least
discrepancy at order two is attained. Its value is three at `k=3,4` and two otherwise. -/
theorem min_discrepancy_order_two (k : ℕ) (hk : 2 ≤ k) :
    (∀ x : CyclicWord (Fin k) (k ^ 2), x.IsDeBruijn 2 → minDisc2 k ≤ x.disc) ∧
      ∃ x : CyclicWord (Fin k) (k ^ 2), x.IsDeBruijn 2 ∧ x.disc = minDisc2 k :=
  min_discrepancy_order_two_of_chain k hk (exists_pathChain k)

end DeBruijn
