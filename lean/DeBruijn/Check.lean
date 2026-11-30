module

public import DeBruijn.Cyc

/-!
# Tests for explicit sequences

This file has what is needed to check a de Bruijn sequence that is given as a list.

* `CyclicWord.isDeBruijn_of_injective`: a cyclic word of length `k^n` whose windows of length
  `n` are pairwise different is a de Bruijn sequence of order `n`.
* `CyclicWord.IsDeBruijn.le_disc`: over at least two symbols, a de Bruijn sequence of order `n`
  has discrepancy at least `n`, because it has the factor `a^n` (Section 2 of the paper).
* `CyclicWord.disc_le_of_psum`: the discrepancy is at most `d` if the partial sums of the
  weights differ by at most `d`.
* `isDeBruijn_cyc` and `disc_cyc_le`: the same two tests for a list, in a form that `decide`
  can evaluate. The second checks the spread of the running count difference twice around
  the word. A passing check certifies the bound. A failing check can arise from a factor
  longer than the word. For example, `[0, 0, 1]` has discrepancy two, but the doubled scan
  reaches three. The exact scan in `dbcheck.py` handles wrapping factors using the one-lap total.
-/

@[expose] public section

namespace DeBruijn

open Finset

namespace CyclicWord

variable {α : Type*} [Fintype α] {N n : ℕ} [NeZero N]

/-- A cyclic word of length `k^n` in which the windows of length `n` at different positions
are different words is a de Bruijn sequence of order `n`. -/
theorem isDeBruijn_of_injective (x : CyclicWord α N) (hN : N = Fintype.card α ^ n)
    (hinj : Function.Injective fun (i : ZMod N) (t : Fin n) => x (i + (t : ℕ))) :
    x.IsDeBruijn n := by
  have hcard : Fintype.card (ZMod N) = Fintype.card (Fin n → α) := by
    rw [ZMod.card, Fintype.card_pi_const, hN]
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  intro w
  obtain ⟨i, hi⟩ := hbij.2 w
  exact ⟨i, fun t => congrFun hi t, fun j hj => hinj ((funext hj).trans hi.symm)⟩

/-- A de Bruijn sequence of order `n` over `k` symbols has the length `k^n`. -/
theorem IsDeBruijn.card_eq {x : CyclicWord α N} (hx : x.IsDeBruijn n) :
    N = Fintype.card α ^ n := by
  have hbij : Function.Bijective fun (i : ZMod N) (t : Fin n) => x (i + (t : ℕ)) :=
    ⟨hx.injective, fun w => by obtain ⟨i, hi, -⟩ := hx w; exact ⟨i, funext hi⟩⟩
  have h := Fintype.card_of_bijective hbij
  rwa [ZMod.card, Fintype.card_pi_const] at h

variable [DecidableEq α]

/-- Over at least two symbols, the constant factor `a^n` gives discrepancy at least `n`. -/
theorem IsDeBruijn.le_disc {x : CyclicWord α N} (hx : x.IsDeBruijn n)
    (hk : 2 ≤ Fintype.card α) : n ≤ x.disc := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  obtain ⟨a, c, hac⟩ := Fintype.one_lt_card_iff.mp hk
  obtain ⟨i, hi, -⟩ := hx (fun _ => a)
  have hnN : n ≤ N := by
    rw [hx.card_eq]
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hk n)
  have h1 : x.count i n a = n := by
    unfold CyclicWord.count
    rw [filter_true_of_mem, card_range]
    intro j hj
    exact hi ⟨j, mem_range.mp hj⟩
  have h2 : x.count i n c = 0 := by
    unfold CyclicWord.count
    rw [card_eq_zero, filter_eq_empty_iff]
    intro j hj h
    exact hac ((hi ⟨j, mem_range.mp hj⟩).symm.trans h)
  have h3 := x.le_disc i hn hnN a c
  omega

/-- The discrepancy is at most `d` if no partial sum of the weights is larger by more than
`d` than an earlier one, twice around the word. -/
theorem disc_le_of_psum (x : CyclicWord α N) (d : ℕ)
    (h : ∀ a c : α, a ≠ c → ∀ s t : ℕ, s ≤ t → t ≤ 2 * N →
      ∑ j ∈ range t, wt a c (x (j : ℕ)) - ∑ j ∈ range s, wt a c (x (j : ℕ)) ≤ d) :
    x.disc ≤ d := by
  rw [disc_le_iff]
  intro i ℓ _ h2 a c
  by_cases hac : a = c
  · subst hac; exact Nat.le_add_right _ _
  have hi := ZMod.val_lt i
  have key := h a c hac i.val (i.val + ℓ) (Nat.le_add_right _ _) (by omega)
  rw [sum_range_add, add_sub_cancel_left] at key
  have e : ∑ j ∈ range ℓ, wt a c (x ((i.val + j : ℕ) : ZMod N))
      = ∑ j ∈ range ℓ, wt a c (x (i + (j : ℕ))) := by
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [e, ← x.count_sub_count] at key
  have h3 : (x.count i ℓ a : ℤ) ≤ ((x.count i ℓ c + d : ℕ) : ℤ) := by push_cast; linarith
  exact_mod_cast h3

end CyclicWord

section lists

variable {β : Type*} {N : ℕ} [NeZero N]

/-- The entry of `cyc l h` at the position `i + t`, as an entry of the list. -/
theorem cyc_add_natCast (l : List β) (h : l.length = N) (i : ZMod N) (t : ℕ) :
    l[(i.val + t) % N]? = some (cyc l h (i + (t : ℕ))) := by
  have hv : (i + (t : ZMod N)).val = (i.val + t) % N := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hlt : (i.val + t) % N < l.length := by
    rw [h]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [List.getElem?_eq_getElem hlt]
  simp only [cyc, hv]

omit [NeZero N] in
/-- The entries of `l ++ l` are those of `l`, read twice. -/
theorem getElem_append_self (l : List β) (t : ℕ) (ht : t < 2 * l.length) :
    (l ++ l)[t]'(by rw [List.length_append]; omega) =
      l[t % l.length]'(Nat.mod_lt _ (by omega)) := by
  by_cases h : t < l.length
  · rw [List.getElem_append_left h]
    simp only [Nat.mod_eq_of_lt h]
  · have h1 : t % l.length = t - l.length := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [List.getElem_append_right (by omega)]
    simp only [h1]

/-- The partial sums along the cyclic word `cyc l h` are those along the list `l ++ l`. -/
theorem sum_range_cyc (l : List β) (h : l.length = N) (f : β → ℤ) (t : ℕ) (ht : t ≤ 2 * N) :
    ∑ j ∈ range t, f (cyc l h (j : ℕ)) = (((l ++ l).take t).map f).sum := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hlt : t < ((l ++ l).map f).length := by
      rw [List.length_map, List.length_append, h]; omega
    rw [sum_range_succ, ih (by omega), List.map_take, List.map_take,
      List.sum_take_succ _ t hlt, List.getElem_map]
    congr 2
    have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have h1 : cyc l h ((t : ℕ) : ZMod N) = l[t % N]'(by rw [h]; exact Nat.mod_lt _ hpos) := by
      have h2 := cyc_add_natCast l h 0 t
      rw [ZMod.val_zero, zero_add, zero_add, List.getElem?_eq_getElem
        (by rw [h]; exact Nat.mod_lt _ hpos)] at h2
      exact (Option.some.inj h2).symm
    rw [h1, getElem_append_self l t (by rw [h]; omega)]
    simp only [h]

end lists

/-- The test of the running sums: reading the list `l` from the running sum `cur`, with the
smallest and the largest sum so far `lo` and `hi`, the largest sum never exceeds the smallest
by more than `d`. -/
def rangeOK {β : Type*} (f : β → ℤ) (d : ℤ) : ℤ → ℤ → ℤ → List β → Bool
  | _, _, _, [] => true
  | lo, hi, cur, b :: l =>
    decide (max hi (cur + f b) - min lo (cur + f b) ≤ d) &&
      rangeOK f d (min lo (cur + f b)) (max hi (cur + f b)) (cur + f b) l

theorem rangeOK_sound {β : Type*} (f : β → ℤ) (d : ℤ) :
    ∀ (l : List β) (lo hi cur : ℤ), rangeOK f d lo hi cur l = true → lo ≤ cur → cur ≤ hi →
      hi - lo ≤ d → ∀ s t : ℕ, s ≤ t →
        ((l.take t).map f).sum - ((l.take s).map f).sum ≤ d ∧
          cur + ((l.take t).map f).sum ≤ lo + d := by
  intro l
  induction l with
  | nil =>
    intro lo hi cur _ h1 h2 h3 s t _
    simp only [List.take_nil, List.map_nil, List.sum_nil, sub_zero, add_zero]
    exact ⟨by linarith, by linarith⟩
  | cons b l ih =>
    intro lo hi cur hok h1 h2 h3 s t hst
    simp only [rangeOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hd, hrec⟩ := hok
    have hlo : min lo (cur + f b) ≤ lo := min_le_left _ _
    have key := ih _ _ _ hrec (min_le_right _ _) (le_max_right _ _) hd
    rcases t with _ | t
    · have hs : s = 0 := by omega
      subst hs
      simp only [List.take_zero, List.map_nil, List.sum_nil, sub_zero, add_zero]
      exact ⟨by linarith, by linarith⟩
    · rcases s with _ | s
      · have k0 := (key 0 t (Nat.zero_le _)).2
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.take_zero,
          List.map_nil, List.sum_nil, sub_zero]
        exact ⟨by linarith, by linarith⟩
      · have k1 := key s t (by omega)
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        exact ⟨by linarith [k1.1], by linarith [k1.2]⟩

section check

variable {α : Type*} [Fintype α] [DecidableEq α] {N n : ℕ} [NeZero N]

omit [DecidableEq α] in
/-- A list of length `k^n` whose cyclic windows of length `n` are pairwise different is a de
Bruijn sequence of order `n`. The hypothesis can be evaluated. -/
theorem isDeBruijn_cyc (l : List α) (h : l.length = N) (hN : N = Fintype.card α ^ n)
    (hnd : ((List.range N).map fun i => (List.range n).map fun t => l[(i + t) % N]?).Nodup) :
    CyclicWord.IsDeBruijn (cyc l h) n := by
  refine CyclicWord.isDeBruijn_of_injective _ hN ?_
  intro i j hij
  have hwin : ∀ i' : ZMod N, (List.range n).map (fun t => l[(i'.val + t) % N]?) =
      (List.range n).map (fun t => some (cyc l h (i' + (t : ℕ)))) := fun i' =>
    List.map_congr_left (fun t _ => cyc_add_natCast l h i' t)
  have heq : (List.range n).map (fun t => l[(i.val + t) % N]?) =
      (List.range n).map (fun t => l[(j.val + t) % N]?) := by
    rw [hwin i, hwin j]
    refine List.map_congr_left fun t ht => ?_
    exact congrArg some (congrFun hij ⟨t, List.mem_range.mp ht⟩)
  exact ZMod.val_injective N (List.inj_on_of_nodup_map hnd
    (List.mem_range.mpr (ZMod.val_lt i)) (List.mem_range.mpr (ZMod.val_lt j)) heq)

/-- A list has discrepancy at most `d` if for every two symbols the running difference of
their numbers, followed twice around the list, stays in a range of at most `d`. The
hypothesis can be evaluated. -/
theorem disc_cyc_le (l : List α) (h : l.length = N) (d : ℕ)
    (hOK : ∀ a c : α, a ≠ c → rangeOK (wt a c) d 0 0 0 (l ++ l) = true) :
    CyclicWord.disc (cyc l h) ≤ d := by
  refine CyclicWord.disc_le_of_psum _ d fun a c hac s t hst ht => ?_
  rw [sum_range_cyc l h _ t ht, sum_range_cyc l h _ s (hst.trans ht)]
  exact (rangeOK_sound (wt a c) d (l ++ l) 0 0 0 (hOK a c hac) le_rfl le_rfl
    (by simp) s t hst).1

end check

end DeBruijn
