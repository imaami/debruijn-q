module

public import DeBruijn.Check

/-!
# A search for de Bruijn sequences of order 2 with discrepancy 2

For `k = 3` and `k = 4` the paper states, from an exhaustive search by machine, that no `k`-ary
de Bruijn sequence of order `2` has discrepancy `2`. This file has that search in a form that
the kernel of Lean can run, and the proof that it misses no sequence.

A de Bruijn sequence of order `2` has the factor `00` exactly once, so it can be read from
there: it starts with `0, 0`. The search extends a word symbol by symbol. It keeps a word only
if its last two symbols are a pair that has not occurred before (`pairFresh`) and no suffix of
it has more than two more symbols `b` than symbols `c`, where `b` is its last symbol
(`runLE`). When the word is complete, the pair of its last and its first symbol must be new
as well. `not_exists_disc_le_two` says: if this search finds nothing, there is no sequence.
The search itself is evaluated by `decide` in `DeBruijn/SmallCases.lean`.
-/

@[expose] public section

namespace DeBruijn

open Finset

/-- A depth-first search. The list `r` is the word so far, with its last symbol first; `fuel`
symbols are still to be added. A word is kept if it passes the test `T`, and a complete word
counts if it passes the test `A`. -/
def search {β : Type*} (T A : List β → Bool) (syms : List β) : ℕ → List β → Bool
  | 0, r => A r
  | fuel + 1, r => syms.any fun b => T (b :: r) && search T A syms fuel (b :: r)

/-- The first `n` terms of a sequence, the last one first. -/
def pre {β : Type*} (u : ℕ → β) (n : ℕ) : List β := (List.range n).map fun j => u (n - 1 - j)

theorem pre_succ {β : Type*} (u : ℕ → β) (n : ℕ) : pre u (n + 1) = u n :: pre u n := by
  unfold pre
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  show u (n + 1 - 1 - (j + 1)) = u (n - 1 - j)
  congr 1
  omega

/-- The search finds every sequence all of whose beginnings pass the test. -/
theorem search_complete {β : Type*} (T A : List β → Bool) (syms : List β) (u : ℕ → β)
    (hu : ∀ j, u j ∈ syms) (t₀ N : ℕ) (hT : ∀ t, t₀ ≤ t → t < N → T (pre u (t + 1)) = true)
    (hA : A (pre u N) = true) :
    ∀ fuel t, t₀ ≤ t → t + fuel = N → search T A syms fuel (pre u t) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro t _ ht
    have : t = N := by omega
    subst this
    exact hA
  | succ fuel ih =>
    intro t ht0 ht
    unfold search
    rw [List.any_eq_true]
    refine ⟨u t, hu t, ?_⟩
    rw [Bool.and_eq_true, ← pre_succ]
    exact ⟨hT t ht0 (by omega), ih (t + 1) (by omega) (by omega)⟩

/-- The pair `(a, b)` is not a pair of successive symbols of the word whose reverse is `l`. -/
def pairFresh {β : Type*} [DecidableEq β] (a b : β) : List β → Bool
  | y :: x :: l => !(decide (x = a) && decide (y = b)) && pairFresh a b (x :: l)
  | _ => true

theorem pairFresh_pre {β : Type*} [DecidableEq β] (a b : β) (u : ℕ → β) :
    ∀ n, (∀ j, j + 1 < n → ¬(u j = a ∧ u (j + 1) = b)) → pairFresh a b (pre u n) = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rcases n with _ | n
    · rfl
    · rw [pre_succ, pre_succ]
      unfold pairFresh
      rw [Bool.and_eq_true, ← pre_succ]
      refine ⟨?_, ih fun j hj => h j (by omega)⟩
      have hn := h n (by omega)
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact not_and_or.mp hn

/-- Reading the list from the running sum `cur`, no running sum is larger than `d`. -/
def runLE {β : Type*} (f : β → ℤ) (d : ℤ) : ℤ → List β → Bool
  | _, [] => true
  | cur, x :: l => decide (cur + f x ≤ d) && runLE f d (cur + f x) l

theorem runLE_pre {β : Type*} (f : β → ℤ) (d : ℤ) (u : ℕ → β) :
    ∀ (n : ℕ) (cur : ℤ), (∀ s, s ≤ n → cur + ∑ j ∈ Ico (n - s) n, f (u j) ≤ d) →
      runLE f d cur (pre u n) = true := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro cur h
    rw [pre_succ]
    unfold runLE
    rw [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · have h1 := h 1 (by omega)
      rw [show n + 1 - 1 = n by omega, Nat.Ico_succ_singleton, sum_singleton] at h1
      exact h1
    · refine ih _ fun s hs => ?_
      have h1 := h (s + 1) (by omega)
      rw [show n + 1 - (s + 1) = n - s by omega, sum_Ico_succ_top (by omega)] at h1
      linarith

/-- The test for a word of the search, given with its last symbol first: its last two symbols
are a new pair, and no suffix has more than two more symbols `b` than symbols `c`, for its
last symbol `b` and every symbol `c`. -/
def stepOK (k : ℕ) (r : List (Fin k)) : Bool :=
  match r with
  | b :: a :: rest =>
    pairFresh a b (a :: rest) && (List.finRange k).all fun c => runLE (wt b c) 2 0 r
  | _ => true

/-- The test for a complete word that starts with the symbol `0`: its last symbol followed by
its first symbol is a new pair. -/
def wrapOK (k : ℕ) [NeZero k] (r : List (Fin k)) : Bool :=
  match r with
  | b :: _ => pairFresh b 0 r
  | [] => true

/-- If the search finds no word, there is no `k`-ary de Bruijn sequence of order `2` with
discrepancy at most `2`. -/
theorem not_exists_disc_le_two (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (h : search (stepOK k) (wrapOK k) (List.finRange k) (k ^ 2 - 2) [0, 0] = false) :
    ¬ ∃ x : CyclicWord (Fin k) (k ^ 2), x.IsDeBruijn 2 ∧ x.disc ≤ 2 := by
  rintro ⟨x, hx, hd⟩
  have hN : 4 ≤ k ^ 2 := by nlinarith
  have : NeZero (k ^ 2) := ⟨by omega⟩
  -- read the sequence from its factor `00`
  obtain ⟨i₀, hi₀, -⟩ := hx (fun _ => 0)
  let u : ℕ → Fin k := fun j => x (i₀ + (j : ℕ))
  have hu0 : u 0 = 0 := by
    show x (i₀ + ((0 : ℕ) : ZMod (k ^ 2))) = 0
    simpa using hi₀ 0
  have hu1 : u 1 = 0 := by
    show x (i₀ + ((1 : ℕ) : ZMod (k ^ 2))) = 0
    simpa using hi₀ 1
  -- different positions have different windows
  have hW : ∀ j j', j < k ^ 2 → j' < k ^ 2 → u j = u j' → u (j + 1) = u (j' + 1) → j = j' := by
    intro j j' hj hj' h0 h1
    have hwin : (fun t : Fin 2 => x (i₀ + (j : ℕ) + (t : ℕ))) =
        fun t : Fin 2 => x (i₀ + (j' : ℕ) + (t : ℕ)) := by
      have h1' : x (i₀ + (j : ℕ) + 1) = x (i₀ + (j' : ℕ) + 1) := by
        have e : ∀ m : ℕ, i₀ + (m : ZMod (k ^ 2)) + 1 = i₀ + ((m + 1 : ℕ) : ZMod (k ^ 2)) := by
          intro m; push_cast; ring
        rw [e j, e j']
        exact h1
      funext t
      revert t
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simp only [Fin.val_zero, Nat.cast_zero, add_zero]
        exact h0
      · simp only [Fin.val_one, Nat.cast_one]
        exact h1'
    have h2 : (j : ZMod (k ^ 2)) = j' := add_left_cancel (hx.injective hwin)
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h2
  -- the sequence is periodic
  have hper : u (k ^ 2) = u 0 := by
    show x (i₀ + ((k ^ 2 : ℕ) : ZMod (k ^ 2))) = x (i₀ + ((0 : ℕ) : ZMod (k ^ 2)))
    rw [ZMod.natCast_self, Nat.cast_zero]
  -- the factors have at most two more symbols `a` than symbols `c`
  have hD : ∀ (a c : Fin k) (s₀ s : ℕ), s ≤ k ^ 2 →
      ∑ j ∈ range s, wt a c (u (s₀ + j)) ≤ 2 := by
    intro a c s₀ s hs
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · simp
    have h1 := (CyclicWord.disc_le_iff x 2).mp hd (i₀ + (s₀ : ℕ)) s hpos hs a c
    have h2 := x.count_sub_count (i₀ + (s₀ : ℕ)) s a c
    have e : ∑ j ∈ range s, wt a c (x (i₀ + (s₀ : ℕ) + (j : ℕ))) =
        ∑ j ∈ range s, wt a c (u (s₀ + j)) := by
      refine sum_congr rfl fun j _ => ?_
      show _ = wt a c (x (i₀ + ((s₀ + j : ℕ) : ZMod (k ^ 2))))
      rw [Nat.cast_add, add_assoc]
    rw [e] at h2
    have h3 : (x.count (i₀ + (s₀ : ℕ)) s a : ℤ) ≤ x.count (i₀ + (s₀ : ℕ)) s c + 2 := by
      exact_mod_cast h1
    linarith
  have key := search_complete (stepOK k) (wrapOK k) (List.finRange k) u
    (fun j => List.mem_finRange _) 2 (k ^ 2) ?_ ?_ (k ^ 2 - 2) 2 le_rfl (by omega)
  · have hpre : pre u 2 = [0, 0] := by
      rw [pre_succ, pre_succ, hu0, hu1]; rfl
    rw [hpre, h] at key
    exact Bool.false_ne_true key
  · -- the test of a beginning
    intro t ht2 htN
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [pre_succ, pre_succ]
    show (pairFresh (u t) (u (t + 1)) (u t :: pre u t) &&
      (List.finRange k).all fun c => runLE (wt (u (t + 1)) c) 2 0 (u (t + 1) :: u t :: pre u t))
      = true
    rw [Bool.and_eq_true, List.all_eq_true, ← pre_succ, ← pre_succ]
    constructor
    · refine pairFresh_pre _ _ u _ fun j hj hjt => ?_
      have := hW j t (by omega) (by omega) hjt.1 hjt.2
      omega
    · intro c _
      refine runLE_pre _ _ u _ _ fun s hs => ?_
      rw [zero_add, sum_Ico_eq_sum_range]
      have h1 := hD (u (t + 1)) c (t + 1 + 1 - s) s (by omega)
      rw [show t + 1 + 1 - (t + 1 + 1 - s) = s by omega]
      exact h1
  · -- the test of the complete word
    obtain ⟨n, hn⟩ : ∃ n, k ^ 2 = n + 1 := ⟨k ^ 2 - 1, by omega⟩
    rw [hn, pre_succ]
    show pairFresh (u n) 0 (u n :: pre u n) = true
    rw [← pre_succ]
    refine pairFresh_pre _ _ u _ fun j hj hjt => ?_
    have h1 : u (j + 1) = u (n + 1) := by rw [hjt.2, ← hn, hper, hu0]
    have := hW j n (by omega) (by omega) hjt.1 h1
    omega

end DeBruijn
