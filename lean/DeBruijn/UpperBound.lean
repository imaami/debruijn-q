module

public import DeBruijn.Counting

/-!
# The upper bound (Section 3.2 and 3.3 of the paper)

`window_bound` is Lemmas 5 and 6 (`lem:id`, `lem:block`) and Proposition 8 (`prop:upper`) in
the general form of Remark 9 (`rem:general`): if the windows of length `n` that begin at `ℓ`
successive positions of a sequence are pairwise different, then the factor of length `ℓ` that
begins `⌊(n-1)/2⌋` positions later has at most `D k n` more symbols `a` than symbols `c`.

`CyclicWord.IsDeBruijn.disc_le` is Proposition 8: a de Bruijn sequence of order `n` has
discrepancy at most `D k n`. `CyclicWord.disc_le_of_injective` is Remark 9 for cyclic words.

The potential `Φ` of the paper appears here as
`T j = ∑_{t < n} (S (j + L) - S (j + t))`, where `S` is the sequence of the partial sums of
the weights and `L = ⌊(n-1)/2⌋`; this is `Φ(U_j)` written with partial sums.
-/

@[expose] public section

namespace DeBruijn

open Finset

/-- `2 * ∑_{t < L+1+R} |L - t| = L (L+1) + R (R+1)`: twice the sum of the absolute values of
the weights `α_q` of the paper. -/
theorem two_mul_sum_abs (L R : ℕ) :
    2 * ∑ t ∈ range (L + 1 + R), |(L : ℤ) - t| = (L : ℤ) * (L + 1) + (R : ℤ) * (R + 1) := by
  induction L with
  | zero =>
    induction R with
    | zero => simp
    | succ R ih =>
      have hR : (0 : ℤ) ≤ R := Int.natCast_nonneg R
      have e : |((0 : ℕ) : ℤ) - ((0 + 1 + R : ℕ) : ℤ)| = (R : ℤ) + 1 := by
        push_cast
        rw [abs_of_nonpos (by linarith)]; ring
      rw [show 0 + 1 + (R + 1) = (0 + 1 + R) + 1 by ring, sum_range_succ, mul_add, ih, e]
      push_cast; ring
  | succ L ih =>
    have hL : (0 : ℤ) ≤ L := Int.natCast_nonneg L
    have e : ∀ t : ℕ, |((L + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ)| = |(L : ℤ) - t| := by
      intro t; congr 1; push_cast; ring
    have e0 : |((L + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)| = (L : ℤ) + 1 := by
      push_cast
      rw [abs_of_nonneg (by linarith)]; ring
    rw [show L + 1 + 1 + R = (L + 1 + R) + 1 by ring, sum_range_succ', mul_add]
    simp only [e]
    rw [ih, e0]
    push_cast; ring

/-- The bound on the potential in the form in which it is used: for `L = ⌊(n-1)/2⌋` and
`R = n - 1 - L` we have `L (L+1) + R (R+1) ≤ n ⌊n/2⌋ + ⌊n/2⌋`, and `⌊n/2⌋ < n`. -/
theorem potential_bound {n : ℕ} (hn : 0 < n) :
    (n - 1) / 2 * ((n - 1) / 2 + 1) + (n - 1 - (n - 1) / 2) * (n - 1 - (n - 1) / 2 + 1)
      ≤ n * (n / 2) + n / 2 ∧ n / 2 < n := by
  refine ⟨?_, by omega⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h1 : (2 * (k + 1) - 1) / 2 = k := by omega
    have h2 : 2 * (k + 1) - 1 - k = k + 1 := by omega
    have h3 : 2 * (k + 1) / 2 = k + 1 := by omega
    rw [h1, h2, h3]
    have : k * (k + 1) + (k + 1) * (k + 1 + 1) = 2 * (k + 1) * (k + 1) := by ring
    rw [this]
    exact Nat.le_add_right _ _
  · have h1 : (2 * k + 1 - 1) / 2 = k := by omega
    have h2 : 2 * k + 1 - 1 - k = k := by omega
    have h3 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2, h3]
    have : k * (k + 1) + k * (k + 1) = (2 * k + 1) * k + k := by ring
    rw [this]

/-- Partial sums of a sequence of numbers of absolute value at most `1` differ by at most the
difference of the lengths. -/
theorem abs_prefix_sub_le (f : ℕ → ℤ) (hf : ∀ t, |f t| ≤ 1) (i j : ℕ) :
    |∑ t ∈ range i, f t - ∑ t ∈ range j, f t| ≤ |(i : ℤ) - j| := by
  have key : ∀ j d : ℕ, |∑ t ∈ range (j + d), f t - ∑ t ∈ range j, f t| ≤ d := by
    intro j d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, sum_range_succ]
      calc |∑ t ∈ range (j + d), f t + f (j + d) - ∑ t ∈ range j, f t|
          = |(∑ t ∈ range (j + d), f t - ∑ t ∈ range j, f t) + f (j + d)| := by
            congr 1; ring
        _ ≤ |∑ t ∈ range (j + d), f t - ∑ t ∈ range j, f t| + |f (j + d)| := abs_add_le _ _
        _ ≤ d + 1 := add_le_add ih (hf _)
        _ = ((d + 1 : ℕ) : ℤ) := by push_cast; ring
  rcases le_total j i with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    calc _ ≤ (d : ℤ) := key j d
      _ = |((j + d : ℕ) : ℤ) - j| := by
          push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Int.natCast_nonneg d)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [abs_sub_comm, abs_sub_comm (i : ℤ)]
    calc _ ≤ (d : ℤ) := key i d
      _ = |((i + d : ℕ) : ℤ) - i| := by
          push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Int.natCast_nonneg d)]

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [DecidableEq α] in
/-- The number `D k n` as an integer, with the sum of Lemma 7. -/
theorem D_cast {a c : α} (hac : a ≠ c) (n : ℕ) :
    (D (Fintype.card α) n : ℤ) =
      ∑ j ∈ range n, ((n - 1).choose j : ℤ) * ((Fintype.card α : ℤ) - 2) ^ (n - 1 - j) *
        (j.choose ((j + 1) / 2) : ℤ) + ((n / 2 : ℕ) : ℤ) := by
  have hk : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨a, c, hac⟩
  rw [D_eq]
  push_cast [Nat.cast_sub hk]
  rfl

/-- **Lemmas 5, 6 and Proposition 8** in the form of Remark 9. Let `u` be a sequence of
symbols such that the windows `u_j ⋯ u_{j+n-1}` for `j < ℓ` are pairwise different. Then the
factor `u_L ⋯ u_{L+ℓ-1}` with `L = ⌊(n-1)/2⌋` has at most `D k n` more symbols `a` than
symbols `c`. -/
theorem window_bound {n : ℕ} (hn : 0 < n) {a c : α} (hac : a ≠ c) (u : ℕ → α) (ℓ : ℕ)
    (hinj : ∀ i < ℓ, ∀ j < ℓ, (∀ s : Fin n, u (i + s) = u (j + s)) → i = j) :
    ∑ j ∈ range ℓ, wt a c (u ((n - 1) / 2 + j)) ≤ (D (Fintype.card α) n : ℤ) := by
  -- the weights, their partial sums, the potential and the scores of the windows
  let f : ℕ → ℤ := fun t => wt a c (u t)
  let L : ℕ := (n - 1) / 2
  let S : ℕ → ℤ := fun i => ∑ t ∈ range i, f t
  let T : ℕ → ℤ := fun j => ∑ t ∈ range n, (S (j + L) - S (j + t))
  let W : ℕ → ℤ := fun j => ∑ t ∈ range n, f (j + t)
  -- Lemma 5: `n y_{j+L} - s(W_j) = Φ(U_{j+1}) - Φ(U_j)`
  have hstep : ∀ j, T (j + 1) - T j = n * f (j + L) - W j := by
    intro j
    have h : ∀ t, (S (j + 1 + L) - S (j + 1 + t)) - (S (j + L) - S (j + t))
        = f (j + L) - f (j + t) := by
      intro t
      have e1 : S (j + 1 + L) = S (j + L) + f (j + L) := by
        rw [show j + 1 + L = (j + L) + 1 by ring]; exact sum_range_succ f (j + L)
      have e2 : S (j + 1 + t) = S (j + t) + f (j + t) := by
        rw [show j + 1 + t = (j + t) + 1 by ring]; exact sum_range_succ f (j + t)
      rw [e1, e2]; ring
    show ∑ t ∈ range n, (S (j + 1 + L) - S (j + 1 + t)) - ∑ t ∈ range n, (S (j + L) - S (j + t))
      = n * f (j + L) - ∑ t ∈ range n, f (j + t)
    rw [← sum_sub_distrib, sum_congr rfl (fun t _ => h t), sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul]
  -- Lemma 6: the sum of Lemma 5 over `j < ℓ` telescopes
  have htel : (n : ℤ) * ∑ j ∈ range ℓ, f (j + L) = ∑ j ∈ range ℓ, W j + (T ℓ - T 0) := by
    rw [← sum_range_sub T ℓ, sum_congr rfl (fun j _ => hstep j), sum_sub_distrib, mul_sum]
    ring
  -- the window scores are scores of pairwise different words
  have hWs : ∀ j, W j = score a c (fun s : Fin n => u (j + s)) := fun j =>
    (Fin.sum_univ_eq_sum_range (fun t => wt a c (u (j + t))) n).symm
  have hP : ∑ j ∈ range ℓ, W j ≤ ∑ w : Fin n → α, max (score a c w) 0 := by
    calc ∑ j ∈ range ℓ, W j
        ≤ ∑ j ∈ range ℓ, max (score a c (fun s : Fin n => u (j + s))) 0 :=
          sum_le_sum fun j _ => by rw [hWs]; exact le_max_left _ _
      _ = ∑ w ∈ (range ℓ).image (fun j => (fun s : Fin n => u (j + s))),
            max (score a c w) 0 := by
          rw [sum_image]
          intro i hi j hj hij
          exact hinj i (by simpa using hi) j (by simpa using hj) (fun s => congrFun hij s)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => le_max_right _ _)
  -- the potential is bounded
  have hTabs : ∀ j, |T j| ≤ ∑ t ∈ range n, |(L : ℤ) - t| := by
    intro j
    calc |T j| ≤ ∑ t ∈ range n, |S (j + L) - S (j + t)| := abs_sum_le_sum_abs _ _
      _ ≤ _ := sum_le_sum fun t _ => by
          calc |S (j + L) - S (j + t)| ≤ |((j + L : ℕ) : ℤ) - ((j + t : ℕ) : ℤ)| :=
                abs_prefix_sub_le f (fun t => abs_wt_le a c (u t)) (j + L) (j + t)
            _ = |(L : ℤ) - t| := by congr 1; push_cast; ring
  have hsum : n = L + 1 + (n - 1 - L) := by
    have : L ≤ n - 1 := Nat.div_le_self _ _
    omega
  have h2 := two_mul_sum_abs L (n - 1 - L)
  rw [← hsum] at h2
  have hTT : T ℓ - T 0 ≤ (L : ℤ) * (L + 1) + ((n - 1 - L : ℕ) : ℤ) * (((n - 1 - L : ℕ) : ℤ) + 1) := by
    have h1 := abs_le.mp (hTabs ℓ)
    have h0 := abs_le.mp (hTabs 0)
    linarith
  -- the arithmetic at the end of the proof of Proposition 8
  obtain ⟨hb1, hb2⟩ := potential_bound hn
  have hb1' : (L : ℤ) * (L + 1) + ((n - 1 - L : ℕ) : ℤ) * (((n - 1 - L : ℕ) : ℤ) + 1)
      ≤ (n : ℤ) * ((n / 2 : ℕ) : ℤ) + ((n / 2 : ℕ) : ℤ) := by exact_mod_cast hb1
  have hb2' : ((n / 2 : ℕ) : ℤ) < n := by exact_mod_cast hb2
  have hnpos : (0 : ℤ) < n := by exact_mod_cast hn
  have hΔ : ∑ j ∈ range ℓ, wt a c (u ((n - 1) / 2 + j)) = ∑ j ∈ range ℓ, f (j + L) :=
    sum_congr rfl fun j _ => by show wt a c (u (L + j)) = wt a c (u (j + L)); rw [add_comm]
  rw [hΔ, D_cast hac]
  have hPn := sum_pos_score hac n
  set p : ℤ := ∑ j ∈ range n, ((n - 1).choose j : ℤ) * ((Fintype.card α : ℤ) - 2) ^ (n - 1 - j) *
    (j.choose ((j + 1) / 2) : ℤ) with hp
  set Δ : ℤ := ∑ j ∈ range ℓ, f (j + L) with hΔ'
  have key : (n : ℤ) * Δ < n * (p + ((n / 2 : ℕ) : ℤ) + 1) := by
    rw [htel]
    have : (n : ℤ) * (p + ((n / 2 : ℕ) : ℤ) + 1) = n * p + (n * ((n / 2 : ℕ) : ℤ) + n) := by ring
    rw [this, ← hPn]
    linarith
  have := lt_of_mul_lt_mul_left key hnpos.le
  linarith

/-- **Remark 9** (`rem:general`). The bound `D k n` holds for every cyclic word whose windows
of length `n ≥ 1` at different positions are different words. -/
theorem CyclicWord.disc_le_of_injective {N n : ℕ} [NeZero N] {x : CyclicWord α N}
    (hx : Function.Injective fun (i : ZMod N) (t : Fin n) => x (i + (t : ℕ))) (hn : 0 < n) :
    x.disc ≤ D (Fintype.card α) n := by
  rw [CyclicWord.disc_le_iff]
  intro i ℓ _ h2 a c
  by_cases hac : a = c
  · subst hac; exact Nat.le_add_right _ _
  have key := window_bound hn hac (fun t : ℕ => x (i - ((n - 1) / 2 : ℕ) + t)) ℓ ?_
  · have e : ∑ j ∈ range ℓ, wt a c (x (i - ((n - 1) / 2 : ℕ) + (((n - 1) / 2 + j : ℕ) : ZMod N)))
        = ∑ j ∈ range ℓ, wt a c (x (i + j)) := by
      refine sum_congr rfl fun j _ => ?_
      congr 2; push_cast; ring
    rw [e, ← x.count_sub_count i ℓ a c] at key
    have : (x.count i ℓ a : ℤ) ≤ ((x.count i ℓ c + D (Fintype.card α) n : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  · intro t ht t' ht' hw
    have huniq : i - ((n - 1) / 2 : ℕ) + (t : ZMod N) = i - ((n - 1) / 2 : ℕ) + (t' : ZMod N) := by
      apply hx
      funext s
      have e1 : i - ((n - 1) / 2 : ℕ) + (t : ZMod N) + ((s : ℕ) : ZMod N)
          = i - ((n - 1) / 2 : ℕ) + ((t + s : ℕ) : ZMod N) := by push_cast; ring
      have e2 : i - ((n - 1) / 2 : ℕ) + (t' : ZMod N) + ((s : ℕ) : ZMod N)
          = i - ((n - 1) / 2 : ℕ) + ((t' + s : ℕ) : ZMod N) := by push_cast; ring
      show x (_ + _) = x (_ + _)
      rw [e1, e2]
      exact hw s
    have h3 : (t : ZMod N) = t' := add_left_cancel huniq
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt_of_lt_of_le ht h2),
      Nat.mod_eq_of_lt (lt_of_lt_of_le ht' h2)] at h3
    exact h3

/-- **Proposition 8** (`prop:upper`). A de Bruijn sequence of order `n ≥ 1` over an alphabet
of `k` symbols has discrepancy at most `D k n`. -/
theorem CyclicWord.IsDeBruijn.disc_le {N n : ℕ} [NeZero N] {x : CyclicWord α N}
    (hx : x.IsDeBruijn n) (hn : 0 < n) : x.disc ≤ D (Fintype.card α) n :=
  CyclicWord.disc_le_of_injective hx.injective hn

end DeBruijn
