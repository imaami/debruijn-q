module

public import DeBruijn.TreeBijection
public import DeBruijn.TreeUniform

/-! # The fixed-root bijection and its sampling consequences (Theorem 3) -/

@[expose] public section

namespace DeBruijn

open TreeCoding

/-- For any fixed root, each tree has precisely one preimage of length
`k^m-m-1`. With independent uniform letters every tree has the same probability.
Every fixed-length sampler that can produce all the trees needs at least
this many random letters. -/
theorem fixed_root_sampling (k m : ℕ) (hk : 2 ≤ k) (r : Fin m → Fin k) :
    ∃ code : (Fin (k^m-m-1) → Fin k) ≃ (deBruijnGraph (Fin k) m).InTree r,
      (∀ t, wordProbability (fun w => code w = t) = 1 / (k : ℚ) ^ (k^m-m-1)) ∧
      ∀ s (sample : (Fin s → Fin k) → (deBruijnGraph (Fin k) m).InTree r),
        Function.Surjective sample → k^m-m-1 ≤ s := by
  let code := spanningTreeCode hk m r
  exact ⟨code, wordProbability_output code, fun _ sample onto =>
    fixed_length_lower_bound hk code sample onto⟩

end DeBruijn
