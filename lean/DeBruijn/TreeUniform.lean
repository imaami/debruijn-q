module

public import DeBruijn.TreeCoding

/-!
# Uniformity of a bijective fixed-length sampler

All probabilities below are exact rational numbers. The input distribution is
counting measure on length-`d` words divided by `k^d`. Its mass on every
Cartesian product of letter events factors, which identifies the source as
independent uniform letters. A bijection takes it to the uniform law.
-/

@[expose] public section

namespace DeBruijn.TreeCoding

open Finset

/-- Probability of an event under the uniform law on length-`d` words.
`k > 0` is needed for normalization when there are letters to draw. -/
noncomputable def wordProbability {k d : ℕ} (event : (Fin d → Fin k) → Prop) : ℚ := by
  classical
  exact ((Finset.univ.filter event).card : ℚ) / (k : ℚ) ^ d

theorem wordProbability_univ {k d : ℕ} (hk : 0 < k) :
    wordProbability (fun _ : Fin d → Fin k => True) = 1 := by
  simp [wordProbability, (by exact_mod_cast hk.ne' : (k : ℚ) ≠ 0)]

/-- The probability of imposing a separate event on each successive letter is
the product of the uniform single-letter probabilities. -/
theorem wordProbability_independent {k d : ℕ} (sets : Fin d → Finset (Fin k)) :
    wordProbability (fun w => ∀ i, w i ∈ sets i) =
      ∏ i, ((sets i).card : ℚ) / k := by
  classical
  unfold wordProbability
  calc
    _ = ((Fintype.piFinset sets).card : ℚ) / k ^ d := by congr 3; ext; simp
    _ = _ := by rw [Fintype.card_piFinset, Nat.cast_prod, Finset.prod_div_distrib]; simp

/-- Every event in the output space has mass equal to its size divided by
the size of the sample space. A decidable equality on the outcome type is
unnecessary. -/
theorem wordProbability_image_event {k d : ℕ} {T : Type*}
    (code : (Fin d → Fin k) ≃ T) (event : Finset T) :
    wordProbability (fun w => code w ∈ event) = (event.card : ℚ) / k ^ d := by
  classical
  unfold wordProbability
  calc
    _ = ((event.map code.symm.toEmbedding).card : ℚ) / k ^ d := by congr 3; ext; simp
    _ = _ := by rw [Finset.card_map]

theorem wordProbability_output {k d : ℕ} {T : Type*} (code : (Fin d → Fin k) ≃ T) (t : T) :
    wordProbability (fun w => code w = t) = 1 / (k : ℚ) ^ d := by
  classical
  simpa using wordProbability_image_event code {t}

end DeBruijn.TreeCoding
