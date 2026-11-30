module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Cyclic words, de Bruijn sequences and the discrepancy

The definitions of Section 2 of the paper, and the number `D k n` of Theorem 1.

* `CyclicWord α N`: for positive `N`, a word whose `N` positions are read modulo `N`;
* `CyclicWord.count x i ℓ a`: the number of occurrences of the symbol `a` in the factor
  `x_i x_{i+1} ⋯ x_{i+ℓ-1}`;
* `CyclicWord.IsDeBruijn x n`: `x` is a de Bruijn sequence of order `n`;
* `CyclicWord.disc x`: the discrepancy of `x`;
* `D k n`: the largest discrepancy of a `k`-ary de Bruijn sequence of order `n` (Theorem 1).
-/

@[expose] public section

namespace DeBruijn

open Finset

/-- A word indexed by `ZMod N`. For `N > 0` these are the `N` positions of a finite cyclic
word. At `N = 0`, Mathlib defines `ZMod 0` as `ℤ`, so the word is indexed by all integers. -/
abbrev CyclicWord (α : Type*) (N : ℕ) : Type _ := ZMod N → α

namespace CyclicWord

variable {α : Type*} {N : ℕ}

/-- `x.count i ℓ a` is the number of occurrences of the symbol `a` in the factor
`x_i x_{i+1} ⋯ x_{i+ℓ-1}`. For `N = 0` this counts along an interval of integers. -/
def count [DecidableEq α] (x : CyclicWord α N) (i : ZMod N) (ℓ : ℕ) (a : α) : ℕ :=
  #{j ∈ range ℓ | x (i + (j : ℕ)) = a}

/-- `x` is a de Bruijn sequence of order `n`: every word of length `n` is
`x_i x_{i+1} ⋯ x_{i+n-1}` for exactly one position `i` modulo `N`. -/
def IsDeBruijn (x : CyclicWord α N) (n : ℕ) : Prop :=
  ∀ w : Fin n → α, ∃! i : ZMod N, ∀ t : Fin n, x (i + (t : ℕ)) = w t

/-- In a de Bruijn sequence the windows of length `n` at different positions are different
words. -/
theorem IsDeBruijn.injective {x : CyclicWord α N} {n : ℕ} (hx : x.IsDeBruijn n) :
    Function.Injective fun (i : ZMod N) (t : Fin n) => x (i + (t : ℕ)) := by
  intro i j hij
  exact (hx (fun t => x (i + (t : ℕ)))).unique (fun _ => rfl) (fun t => (congrFun hij t).symm)

/-- The discrepancy of the cyclic word `x`: the largest value of `|f|_a - |f|_c`, where `f`
runs over the factors of `x`, which begin at a position `i < N` and have a length `ℓ` with
`1 ≤ ℓ ≤ N`, and `a`, `c` run over the symbols. The subtraction is the one of `ℕ`, which
does not change the largest value, as that is not negative. For `N = 0` the range of starts
is empty and the result is zero. See `disc_le_iff` for the positive-length case. -/
def disc [Fintype α] [DecidableEq α] (x : CyclicWord α N) : ℕ :=
  (range N).sup fun i => (Icc 1 N).sup fun ℓ => univ.sup fun a : α => univ.sup fun c : α =>
    x.count i ℓ a - x.count i ℓ c

section disc

variable [Fintype α] [DecidableEq α] [NeZero N]

/-- The discrepancy is at most `d` exactly if `|f|_a ≤ |f|_c + d` for every factor `f` and all
symbols `a` and `c`. -/
theorem disc_le_iff (x : CyclicWord α N) (d : ℕ) :
    x.disc ≤ d ↔ ∀ (i : ZMod N) (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ N → ∀ a c : α,
      x.count i ℓ a ≤ x.count i ℓ c + d := by
  simp only [disc, Finset.sup_le_iff, mem_range, mem_Icc, mem_univ, true_imp_iff, and_imp,
    tsub_le_iff_left]
  constructor
  · intro h i ℓ h1 h2 a c
    have := h i.val (ZMod.val_lt i) ℓ h1 h2 a c
    rwa [ZMod.natCast_zmod_val] at this
  · intro h i _ ℓ h1 h2 a c
    exact h i ℓ h1 h2 a c

/-- Every factor gives a lower bound for the discrepancy. -/
theorem le_disc (x : CyclicWord α N) (i : ZMod N) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ N) (a c : α) :
    x.count i ℓ a ≤ x.count i ℓ c + x.disc :=
  (disc_le_iff x x.disc).mp le_rfl i ℓ h1 h2 a c

end disc

end CyclicWord

/-- The weight of the symbol `b` with respect to the pair `a ≠ c`: it is `1` for `b = a`,
`-1` for `b = c` and `0` otherwise. This is `y` in Section 3.1 of the paper. -/
def wt {α : Type*} [DecidableEq α] (a c b : α) : ℤ :=
  (if b = a then 1 else 0) - (if b = c then 1 else 0)

/-- The score of a word: the number of its symbols `a` minus the number of its symbols `c`. -/
def score {α : Type*} [DecidableEq α] (a c : α) {n : ℕ} (w : Fin n → α) : ℤ :=
  ∑ i, wt a c (w i)

section wt

variable {α : Type*} [DecidableEq α]

theorem wt_self_left {a c : α} (h : a ≠ c) : wt a c a = 1 := by simp [wt, h]

theorem wt_self_right {a c : α} (h : a ≠ c) : wt a c c = -1 := by simp [wt, h.symm]

theorem abs_wt_le (a c b : α) : |wt a c b| ≤ 1 := by
  unfold wt
  split_ifs <;> simp

theorem wt_le_one (a c b : α) : wt a c b ≤ 1 := (abs_le.mp (abs_wt_le a c b)).2

theorem neg_one_le_wt (a c b : α) : -1 ≤ wt a c b := (abs_le.mp (abs_wt_le a c b)).1

/-- The difference of the numbers of two symbols in a factor is a sum of weights. -/
theorem CyclicWord.count_sub_count {N : ℕ} (x : CyclicWord α N) (i : ZMod N) (ℓ : ℕ) (a c : α) :
    (x.count i ℓ a : ℤ) - x.count i ℓ c = ∑ j ∈ range ℓ, wt a c (x (i + j)) := by
  simp only [CyclicWord.count, wt, Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end wt

/-- The number `D(k,n)` of Theorem 1 of the paper,
`∑_{t=1}^{n} C(n-1,t-1) (k-2)^{n-t} C(t-1,⌊t/2⌋) + ⌊n/2⌋`, with `0^0 = 1`. -/
def D (k n : ℕ) : ℕ :=
  ∑ t ∈ Icc 1 n, (n - 1).choose (t - 1) * (k - 2) ^ (n - t) * (t - 1).choose (t / 2) + n / 2

/-- The sum in `D k n` with the index shifted by one. -/
theorem D_eq (k n : ℕ) :
    D k n = ∑ j ∈ range n, (n - 1).choose j * (k - 2) ^ (n - 1 - j) * j.choose ((j + 1) / 2)
      + n / 2 := by
  unfold D
  congr 1
  rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.sum_Ico_add' (fun t => (n - 1).choose (t - 1) * (k - 2) ^ (n - t) *
      (t - 1).choose (t / 2)) 0 n 1]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Nat.sub_sub, Nat.add_comm]

end DeBruijn
