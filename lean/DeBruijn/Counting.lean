module

public import DeBruijn.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The sum of the positive scores (Lemma 7 of the paper, `lem:P`)

For two different symbols `a`, `c` of an alphabet of `k` symbols, the positive scores of the
words of length `n` add up to

`P = n * ∑_{j < n} C(n-1,j) (k-2)^(n-1-j) C(j,⌊(j+1)/2⌋)`.

The proof follows the paper: a word is built symbol by symbol, a symbol changes the score by
`1`, `-1` or `0`, in `1`, `1` and `k - 2` ways, and the positive part is summed against two
binomial expansions.
-/

@[expose] public section

namespace DeBruijn

open Finset

section numeric

/-- One symbol more: the score goes up by one, down by one, or stays, the last in `q` ways. -/
def Lam (q : ℤ) (F : ℤ → ℤ) : ℤ → ℤ := fun u => F (u + 1) + F (u - 1) + q * F u

/-- The sum of `F` over the `2^j` words of length `j` in the two symbols `a` and `c`,
sorted by the number `i` of symbols `a`. -/
def Bin (j : ℕ) (F : ℤ → ℤ) (u : ℤ) : ℤ :=
  ∑ i ∈ range (j + 1), (j.choose i : ℤ) * F (u + 2 * i - j)

/-- The step of the binomial theorem, for an arbitrary sequence of numbers. -/
theorem binom_shift (j : ℕ) (H : ℕ → ℤ) :
    ∑ i ∈ range (j + 2), ((j + 1).choose i : ℤ) * H i =
      ∑ i ∈ range (j + 1), (j.choose i : ℤ) * H (i + 1) +
        ∑ i ∈ range (j + 1), (j.choose i : ℤ) * H i := by
  rw [sum_range_succ' _ (j + 1), sum_range_succ' (fun i => (j.choose i : ℤ) * H i) j]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right,
    Nat.cast_one, one_mul]
  rw [sum_range_succ (fun i => ((j.choose (i + 1) : ℕ) : ℤ) * H (i + 1)) j]
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
  ring

theorem Bin_succ (j : ℕ) (F : ℤ → ℤ) (u : ℤ) :
    Bin (j + 1) F u = Bin j F (u + 1) + Bin j F (u - 1) := by
  unfold Bin
  have h := binom_shift j (fun i => F (u - 1 + 2 * (i : ℤ) - j))
  have e1 : ∑ i ∈ range (j + 1 + 1), (((j + 1).choose i : ℕ) : ℤ) * F (u + 2 * (i : ℤ) - ((j + 1 : ℕ) : ℤ))
      = ∑ i ∈ range (j + 2), (((j + 1).choose i : ℕ) : ℤ) * F (u - 1 + 2 * (i : ℤ) - j) := by
    refine sum_congr rfl fun i _ => ?_
    congr 2; push_cast; ring
  have e2 : ∑ i ∈ range (j + 1), ((j.choose i : ℕ) : ℤ) * F (u + 1 + 2 * (i : ℤ) - j)
      = ∑ i ∈ range (j + 1), ((j.choose i : ℕ) : ℤ) * F (u - 1 + 2 * ((i + 1 : ℕ) : ℤ) - j) := by
    refine sum_congr rfl fun i _ => ?_
    congr 2; push_cast; ring
  rw [e1, e2, h]

theorem iterate_Lam (q : ℤ) (m : ℕ) (F : ℤ → ℤ) (u : ℤ) :
    (Lam q)^[m] F u = ∑ j ∈ range (m + 1), (m.choose j : ℤ) * q ^ (m - j) * Bin j F u := by
  induction m generalizing u with
  | zero => simp [Bin]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    show (Lam q)^[m] F (u + 1) + (Lam q)^[m] F (u - 1) + q * (Lam q)^[m] F u = _
    rw [ih, ih, ih]
    have h := binom_shift m (fun j => q ^ (m + 1 - j) * Bin j F u)
    have e1 : ∑ j ∈ range (m + 1 + 1), (((m + 1).choose j : ℕ) : ℤ) * q ^ (m + 1 - j) * Bin j F u
        = ∑ j ∈ range (m + 2), (((m + 1).choose j : ℕ) : ℤ) * (q ^ (m + 1 - j) * Bin j F u) := by
      refine sum_congr rfl fun j _ => ?_
      ring
    have e2 : ∑ j ∈ range (m + 1), ((m.choose j : ℕ) : ℤ) * (q ^ (m + 1 - (j + 1)) * Bin (j + 1) F u)
        = ∑ j ∈ range (m + 1), ((m.choose j : ℕ) : ℤ) * q ^ (m - j) * Bin j F (u + 1) +
          ∑ j ∈ range (m + 1), ((m.choose j : ℕ) : ℤ) * q ^ (m - j) * Bin j F (u - 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_add_right, Bin_succ]; ring
    have e3 : ∑ j ∈ range (m + 1), ((m.choose j : ℕ) : ℤ) * (q ^ (m + 1 - j) * Bin j F u)
        = q * ∑ j ∈ range (m + 1), ((m.choose j : ℕ) : ℤ) * q ^ (m - j) * Bin j F u := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have : m + 1 - j = m - j + 1 := by have := mem_range.mp hj; omega
      rw [this, pow_succ]; ring
    rw [e1, h, e2, e3]

/-- The positive scores of the `2^j` words in two symbols add up to `j * C(j-1,⌊j/2⌋)`. -/
theorem Bin_pos (j : ℕ) :
    Bin j (fun u => max u 0) 0 = (j : ℤ) * ((j - 1).choose (j / 2) : ℤ) := by
  rcases j with _ | u
  · simp [Bin]
  unfold Bin
  dsimp only
  have hsplit : u + 1 + 1 = ((u + 1) / 2 + 1) + (u + 1 - (u + 1) / 2) := by omega
  rw [hsplit, sum_range_add]
  have h1 : ∑ i ∈ range ((u + 1) / 2 + 1),
      (((u + 1).choose i : ℕ) : ℤ) * max (0 + 2 * (i : ℤ) - ((u + 1 : ℕ) : ℤ)) 0 = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hi' : i ≤ (u + 1) / 2 := by have := mem_range.mp hi; omega
    have : (0 : ℤ) + 2 * (i : ℤ) - ((u + 1 : ℕ) : ℤ) ≤ 0 := by
      have : 2 * i ≤ u + 1 := by omega
      push_cast; linarith [(Nat.cast_le (α := ℤ)).mpr this]
    rw [max_eq_right this, mul_zero]
  rw [h1, zero_add]
  have h2 : ∀ r ∈ range (u + 1 - (u + 1) / 2),
      (((u + 1).choose ((u + 1) / 2 + 1 + r) : ℕ) : ℤ) *
        max (0 + 2 * (((u + 1) / 2 + 1 + r : ℕ) : ℤ) - ((u + 1 : ℕ) : ℤ)) 0 =
      ((u + 1 : ℕ) : ℤ) * ((u.choose ((u + 1) / 2 + r) : ℤ) - (u.choose ((u + 1) / 2 + (r + 1)) : ℤ))
      := by
    intro r hr
    have hr' : (u + 1) / 2 + 1 + r ≤ u + 1 := by have := mem_range.mp hr; omega
    set i' := (u + 1) / 2 + r with hi'
    have hi1 : (u + 1) / 2 + 1 + r = i' + 1 := by omega
    have hi2 : (u + 1) / 2 + (r + 1) = i' + 1 := by omega
    have hle : i' ≤ u := by omega
    have hpos : (0 : ℤ) ≤ 0 + 2 * ((i' + 1 : ℕ) : ℤ) - ((u + 1 : ℕ) : ℤ) := by
      have : u + 1 ≤ 2 * (i' + 1) := by omega
      push_cast; linarith [(Nat.cast_le (α := ℤ)).mpr this]
    rw [hi1, hi2, max_eq_left hpos]
    have A : ((u + 1 : ℕ) : ℤ) * (u.choose i' : ℤ) = ((u + 1).choose (i' + 1) : ℤ) * ((i' : ℤ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq u i'
    have B : (u.choose (i' + 1) : ℤ) * ((u + 1 : ℕ) : ℤ) =
        ((u + 1).choose (i' + 1) : ℤ) * ((u : ℤ) - i') := by
      have := Nat.choose_mul_succ_eq u (i' + 1)
      have h3 : u + 1 - (i' + 1) = u - i' := by omega
      rw [h3] at this
      have h4 : ((u - i' : ℕ) : ℤ) = (u : ℤ) - i' := Nat.cast_sub hle
      rw [← h4]
      exact_mod_cast this
    push_cast at A B ⊢
    calc (((u + 1).choose (i' + 1) : ℕ) : ℤ) * (0 + 2 * ((i' : ℤ) + 1) - ((u : ℤ) + 1))
        = (((u + 1).choose (i' + 1) : ℕ) : ℤ) * ((i' : ℤ) + 1) -
            (((u + 1).choose (i' + 1) : ℕ) : ℤ) * ((u : ℤ) - i') := by ring
      _ = ((u : ℤ) + 1) * (u.choose i' : ℤ) - (u.choose (i' + 1) : ℤ) * ((u : ℤ) + 1) := by
          rw [A, B]
      _ = _ := by ring
  rw [sum_congr rfl h2, ← mul_sum,
    sum_range_sub' (fun r => (u.choose ((u + 1) / 2 + r) : ℤ))]
  have h5 : (u + 1) / 2 + (u + 1 - (u + 1) / 2) = u + 1 := by omega
  rw [h5, Nat.choose_succ_self]
  simp

end numeric

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A sum over the symbols of a function of the weight. -/
theorem sum_wt {a c : α} (hac : a ≠ c) (G : ℤ → ℤ) :
    ∑ b : α, G (wt a c b) = G 1 + G (-1) + ((Fintype.card α : ℤ) - 2) * G 0 := by
  have h : ∀ b : α, G (wt a c b) =
      (if b = a then G 1 - G 0 else 0) + (if b = c then G (-1) - G 0 else 0) + G 0 := by
    intro b
    unfold wt
    by_cases h1 : b = a
    · have h2 : b ≠ c := fun h => hac (h1.symm.trans h)
      simp [h1, hac]
    · by_cases h2 : b = c
      · simp [h2, hac.symm]
      · simp [h1, h2]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul]
  ring

omit [Fintype α] in
theorem score_cons (a c : α) {m : ℕ} (b : α) (v : Fin m → α) :
    score a c (Fin.cons b v : Fin (m + 1) → α) = wt a c b + score a c v := by
  simp [score, Fin.sum_univ_succ]

omit [Fintype α] in
theorem score_snoc (a c : α) {m : ℕ} (v : Fin m → α) (b : α) :
    score a c (Fin.snoc v b : Fin (m + 1) → α) = score a c v + wt a c b := by
  simp [score, Fin.sum_univ_castSucc]

/-- A sum of a function of the score over all words of length `m`. -/
theorem sum_words_eq_iterate {a c : α} (hac : a ≠ c) (m : ℕ) (F : ℤ → ℤ) (u : ℤ) :
    ∑ w : Fin m → α, F (u + score a c w) = (Lam ((Fintype.card α : ℤ) - 2))^[m] F u := by
  induction m generalizing u with
  | zero => simp [score]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    calc ∑ w : Fin (m + 1) → α, F (u + score a c w)
        = ∑ p : α × (Fin m → α), F (u + score a c (Fin.cons p.1 p.2 : Fin (m + 1) → α)) :=
          (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ fun p => rfl).symm
      _ = ∑ b : α, ∑ v : Fin m → α, F (u + wt a c b + score a c v) := by
          rw [Fintype.sum_prod_type]; simp only [score_cons, add_assoc]
      _ = ∑ b : α, (Lam ((Fintype.card α : ℤ) - 2))^[m] F (u + wt a c b) := by simp only [ih]
      _ = _ := by
          rw [sum_wt hac (fun t => (Lam ((Fintype.card α : ℤ) - 2))^[m] F (u + t))]
          simp [Lam, sub_eq_add_neg]

/-- **Lemma 7** (`lem:P`). The positive scores of the words of length `n` add up to
`n * ∑_{j < n} C(n-1,j) (k-2)^(n-1-j) C(j,⌊(j+1)/2⌋)`; the sum is the one in `D k n`. -/
theorem sum_pos_score {a c : α} (hac : a ≠ c) (n : ℕ) :
    ∑ w : Fin n → α, max (score a c w) 0 =
      (n : ℤ) * ∑ j ∈ range n, ((n - 1).choose j : ℤ) * ((Fintype.card α : ℤ) - 2) ^ (n - 1 - j) *
        (j.choose ((j + 1) / 2) : ℤ) := by
  have h := sum_words_eq_iterate hac n (fun u => max u 0) 0
  simp only [zero_add] at h
  rw [h, iterate_Lam]
  rcases n with _ | m
  · simp [Bin]
  rw [sum_range_succ', mul_sum]
  simp only [Bin_pos, Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel,
    Nat.add_sub_add_right]
  refine sum_congr rfl fun j _ => ?_
  have A : ((m + 1 : ℕ) : ℤ) * (m.choose j : ℤ) = ((m + 1).choose (j + 1) : ℤ) * ((j : ℤ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m j
  push_cast at A ⊢
  calc (((m + 1).choose (j + 1) : ℕ) : ℤ) * ((Fintype.card α : ℤ) - 2) ^ (m - j) *
        (((j : ℤ) + 1) * (j.choose ((j + 1) / 2) : ℤ))
      = ((((m + 1).choose (j + 1) : ℕ) : ℤ) * ((j : ℤ) + 1)) *
          (((Fintype.card α : ℤ) - 2) ^ (m - j) * (j.choose ((j + 1) / 2) : ℤ)) := by ring
    _ = (((m : ℤ) + 1) * (m.choose j : ℤ)) *
          (((Fintype.card α : ℤ) - 2) ^ (m - j) * (j.choose ((j + 1) / 2) : ℤ)) := by rw [A]
    _ = _ := by ring

end DeBruijn
