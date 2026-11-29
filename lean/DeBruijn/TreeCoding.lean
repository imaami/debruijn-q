module

public import DeBruijn.Basic
public import DeBruijn.TreeStage
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Input length and composition of the fixed-root codes of Section 5

A lift from dimension `j` to `j+1` reads `(k-1)k^j-1` symbols. The lengths
telescope, so the composite map can split its input word at the exact place
where the preceding lift ended. The step bijections are explicit parameters.
-/

@[expose] public section

namespace DeBruijn.TreeCoding

/-- Free list entries at level `j+1`, for a prescribed root edge. -/
def extra (k j : ℕ) : ℕ := (k - 1) * k ^ j - 1

/-- Total symbols up to and including dimension `m`. -/
def budget (k m : ℕ) : ℕ := k ^ m - m - 1

theorem budget_zero (k : ℕ) : budget k 0 = 0 := by simp [budget]

theorem budget_succ {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    budget k (m + 1) = budget k m + extra k m := by
  have hx : m < k ^ m := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hk _)
  have he : 0 < (k - 1) * k ^ m := Nat.mul_pos (by omega) (by omega)
  have hstep : k ^ (m + 1) = k ^ m + (k - 1) * k ^ m := by
    calc
      _ = k * k ^ m := by rw [pow_succ, Nat.mul_comm]
      _ = (1 + (k - 1)) * k ^ m := by congr 1; omega
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  unfold budget extra
  omega

theorem sum_extra {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    ∑ j ∈ Finset.range m, extra k j = budget k m := by
  induction m with
  | zero => simp [budget_zero]
  | succ m ih => rw [Finset.sum_range_succ, ih, budget_succ hk]

/-- If each level uses at most `C` operations per edge, all levels together
use at most `2 C k^m` operations. The constant is independent of `k`. -/
theorem total_work_le {k : ℕ} (hk : 2 ≤ k) (C m : ℕ) (work : ℕ → ℕ)
    (h : ∀ j < m, work j ≤ C * k ^ (j + 1)) :
    ∑ j ∈ Finset.range m, work j ≤ 2 * C * k ^ m := by
  have sum_le (n : ℕ) : (∑ j ∈ Finset.range n, k ^ (j + 1)) ≤ 2 * k ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hg : 2 * k ^ m ≤ k ^ (m + 1) := by
        rw [pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ hk
      omega
  calc
    _ ≤ ∑ j ∈ Finset.range m, C * k ^ (j + 1) :=
      Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)
    _ = C * ∑ j ∈ Finset.range m, k ^ (j + 1) := (Finset.mul_sum ..).symm
    _ ≤ C * (2 * k ^ m) := Nat.mul_le_mul_left C (sum_le m)
    _ = _ := by ring

/-- Concatenate the codes along the successive prefixes of the requested root.
Both encoding and decoding are specified by the resulting equivalence. -/
def compose {k : ℕ} (hk : 2 ≤ k)
    (T : (m : ℕ) → (Fin m → Fin k) → Type*)
    (base : ∀ r, (Fin (budget k 0) → Fin k) ≃ T 0 r)
    (step : ∀ j (r : Fin (j + 1) → Fin k),
      (T j (Fin.init r) × (Fin (extra k j) → Fin k)) ≃ T (j + 1) r) :
    ∀ m r, (Fin (budget k m) → Fin k) ≃ T m r
  | 0, r => base r
  | m + 1, r =>
    (Equiv.cast (congrArg (fun n => Fin n → Fin k) (budget_succ hk m))).trans <|
      (Fin.appendEquiv _ _).symm.trans <|
        (Equiv.prodCongr (compose hk T base step m (Fin.init r)) (Equiv.refl _)).trans (step m r)

/-- Dimension zero has one vertex and the unique tree has no edges. -/
def baseTree {α : Type*} (r : Fin 0 → α) : (deBruijnGraph α 0).InTree r where
  parent _ := none
  atRoot := rfl
  source := by simp
  reaches v := by rw [Subsingleton.elim v r]; exact .root

def baseTreeCode (k : ℕ) (r : Fin 0 → Fin k) :
    (Fin (budget k 0) → Fin k) ≃ (deBruijnGraph (Fin k) 0).InTree r where
  toFun _ := baseTree r
  invFun _ i := Fin.elim0 (Fin.cast (budget_zero k) i)
  left_inv _ := funext fun i => Fin.elim0 (Fin.cast (budget_zero k) i)
  right_inv t := by
    apply ArcGraph.ParentTree.ext
    funext v
    rw [Subsingleton.elim v r]
    exact t.atRoot.symm

/-- The compositional part of Theorem 3. The argument `lift` is the fixed-root
one-level bijection on a line graph, with exactly the free entries of its lists. -/
def codeOfLineEquiv {k : ℕ} (hk : 2 ≤ k)
    (lift : ∀ j (r : Fin (j + 1) → Fin k),
      ((deBruijnGraph (Fin k) j).InTree (Fin.init r) × (Fin (extra k j) → Fin k)) ≃
        (deBruijnGraph (Fin k) j).LineTree r)
    (m : ℕ) (r : Fin m → Fin k) :
    (Fin (budget k m) → Fin k) ≃ (deBruijnGraph (Fin k) m).InTree r :=
  compose hk _ (baseTreeCode k) (fun j r => (lift j r).trans (stageLineTreeEquiv r).symm) m r

/-- Every surjective fixed-length sampler uses at least as many symbols as
any bijective code for the same outcomes. Surjectivity alone suffices. -/
theorem fixed_length_lower_bound {k d s : ℕ} (hk : 2 ≤ k) {T : Type*}
    (code : (Fin d → Fin k) ≃ T) (sample : (Fin s → Fin k) → T)
    (onto : Function.Surjective sample) : d ≤ s := by
  have h := Fintype.card_le_of_surjective (code.symm ∘ sample)
    (code.symm.surjective.comp onto)
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < k)).mp h

end DeBruijn.TreeCoding
