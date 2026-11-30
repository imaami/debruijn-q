module

public import DeBruijn.Check
public import DeBruijn.Counting

/-!
# Chains as blocks (Proposition 15 of the paper, `prop:blocks`)

A chain on `k` symbols consists of `k` paths, each a permutation of the symbols. In this file
it is given by a function `P`, where `P q r` is the symbol at the place `r` of the path `q`,
for `q, r < k`. The cyclic word `P_0 P_1 ⋯ P_{k-1}` is `blockWord k P`.

For a nonempty alphabet, `IsBlockChain.isDeBruijn` proves that the cyclic word of a chain
is a de Bruijn sequence of order `2`. For `k ≥ 2`, `IsBlockChain.disc_eq` proves that its
discrepancy is `2`. These are the sequence claims of Proposition 15. `IsBlockChain.exists_last`
and `IsBlockChain.last_inj` say that every symbol is the last symbol of exactly one path.

Chains as lists of paths, which is the form of the definition in the paper, are in
`DeBruijn/Chain.lean`.
-/

@[expose] public section

namespace DeBruijn

open Finset

variable {α : Type*}

/-- A chain on `k` symbols, given by its blocks: `P q r` is the symbol at the place `r` of
the path `q`. Every path has `k` different symbols; the path after the path `q`, cyclically,
starts with the last symbol of the path `q`; and no arc occurs twice. -/
structure IsBlockChain (k : ℕ) (P : ℕ → ℕ → α) : Prop where
  inj : ∀ q < k, ∀ r < k, ∀ r' < k, P q r = P q r' → r = r'
  link : ∀ q < k, P ((q + 1) % k) 0 = P q (k - 1)
  arcs : ∀ q < k, ∀ q' < k, ∀ r r' : ℕ, r + 1 < k → r' + 1 < k →
    P q r = P q' r' → P q (r + 1) = P q' (r' + 1) → q = q' ∧ r = r'

/-- The cyclic word `P_0 P_1 ⋯ P_{k-1}` of the blocks `P`. -/
def blockWord (k : ℕ) (P : ℕ → ℕ → α) : CyclicWord α (k * k) :=
  fun i => P (i.val / k) (i.val % k)

/-- Division with remainder of `q * k + r`. -/
theorem div_mod_block {k q r : ℕ} (hr : r < k) : (q * k + r) / k = q ∧ (q * k + r) % k = r := by
  have hk : 0 < k := by omega
  refine ⟨?_, Nat.mul_add_mod_of_lt hr⟩
  rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero]

theorem block_lt {k q r : ℕ} (hq : q < k) (hr : r < k) : q * k + r < k * k := by
  calc q * k + r < q * k + k := by omega
    _ = (q + 1) * k := by ring
    _ ≤ k * k := Nat.mul_le_mul_right k hq

section word

variable {k : ℕ} [NeZero k] {P : ℕ → ℕ → α}

theorem val_add_natCast {N : ℕ} [NeZero N] (i : ZMod N) (s : ℕ) :
    (i + (s : ZMod N)).val = (i.val + s) % N := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

omit [NeZero k] in
/-- The symbol of the cyclic word at the place `r` of the block `q`. -/
theorem blockWord_natCast (q r : ℕ) (hr : r < k) :
    blockWord k P ((q * k + r : ℕ) : ZMod (k * k)) = P (q % k) r := by
  unfold blockWord
  rw [ZMod.val_natCast, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Dvd.intro k rfl),
    (div_mod_block hr).1, (div_mod_block hr).2]

/-- The symbol after the one at the place `r` of the block `q`. -/
theorem blockWord_succ (hP : IsBlockChain k P) (i : ZMod (k * k)) :
    blockWord k P (i + 1) =
      if i.val % k + 1 < k then P (i.val / k) (i.val % k + 1) else P (i.val / k) (k - 1) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hi := ZMod.val_lt i
  have hq : i.val / k < k := Nat.div_lt_of_lt_mul hi
  have hr : i.val % k < k := Nat.mod_lt _ hk
  have ht : i.val / k * k + i.val % k = i.val := Nat.div_add_mod' _ _
  have e1 : i + 1 = (((i.val / k) * k + (i.val % k + 1) : ℕ) : ZMod (k * k)) := by
    rw [← Nat.add_assoc, ht]; push_cast; rw [ZMod.natCast_zmod_val]
  by_cases h : i.val % k + 1 < k
  · rw [ite_eq_left h, e1, blockWord_natCast _ _ h, Nat.mod_eq_of_lt hq]
  · rw [ite_eq_right h]
    have h1 : i.val % k + 1 = k := by omega
    have e2 : i + 1 = (((i.val / k + 1) * k + 0 : ℕ) : ZMod (k * k)) := by
      rw [e1, h1]; congr 1; ring
    rw [e2, blockWord_natCast _ _ hk]
    exact hP.link _ hq

end word

/-- The partial sums of the weights over a part of a path are `-1`, `0` or `1`. -/
theorem abs_sum_range_wt_le [DecidableEq α] (f : ℕ → α) {k : ℕ}
    (hf : ∀ r < k, ∀ r' < k, f r = f r' → r = r') (a c : α) {r : ℕ} (hr : r ≤ k) :
    -1 ≤ ∑ j ∈ range r, wt a c (f j) ∧ ∑ j ∈ range r, wt a c (f j) ≤ 1 := by
  have h1 : ∀ b : α, #{j ∈ range r | f j = b} ≤ 1 := by
    intro b
    rw [card_le_one]
    intro j hj j' hj'
    rw [mem_filter, mem_range] at hj hj'
    exact hf j (by omega) j' (by omega) (hj.2.trans hj'.2.symm)
  have h2 : ∑ j ∈ range r, wt a c (f j) =
      (#{j ∈ range r | f j = a} : ℤ) - #{j ∈ range r | f j = c} := by
    simp only [wt, sum_sub_distrib, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  have ha := h1 a
  have hc := h1 c
  rw [h2]
  constructor <;> omega

section chain

variable [Fintype α] {k : ℕ} {P : ℕ → ℕ → α}

/-- Every symbol occurs in every path. -/
theorem IsBlockChain.exists_pos (hP : IsBlockChain k P) (hk : k = Fintype.card α) {q : ℕ}
    (hq : q < k) (x : α) : ∃ r < k, P q r = x := by
  have hinj : Function.Injective (fun r : Fin k => P q r) := fun r r' h =>
    Fin.ext (hP.inj q hq r r.isLt r' r'.isLt h)
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [Fintype.card_fin, hk]⟩
  obtain ⟨r, hr⟩ := hbij.2 x
  exact ⟨r, r.isLt, hr⟩

/-- **Proposition 15**, first statement. Every symbol is the last symbol of a path: otherwise
it would have a successor in each of the `k` paths, and these `k` successors would be
different symbols other than itself. -/
theorem IsBlockChain.exists_last [DecidableEq α] (hP : IsBlockChain k P)
    (hk : k = Fintype.card α) (x : α) : ∃ q < k, P q (k - 1) = x := by
  by_contra hcon
  push Not at hcon
  have hpos : ∀ q : Fin k, ∃ r, r + 1 < k ∧ P q r = x := by
    intro q
    obtain ⟨r, hr, hrx⟩ := hP.exists_pos hk q.isLt x
    refine ⟨r, ?_, hrx⟩
    by_contra h
    have h1 : r = k - 1 := by omega
    exact hcon q q.isLt (h1 ▸ hrx)
  choose r hr hrx using hpos
  let g : Fin k → {y : α // ¬ y = x} := fun q => ⟨P q (r q + 1), by
    intro h
    have h1 := hP.inj q q.isLt (r q + 1) (hr q) (r q) (by have := hr q; omega)
      (h.trans (hrx q).symm)
    omega⟩
  have hg : Function.Injective g := by
    intro q q' h
    have h' : P q (r q + 1) = P q' (r q' + 1) := congrArg Subtype.val h
    exact Fin.ext (hP.arcs q q.isLt q' q'.isLt (r q) (r q') (hr q) (hr q')
      ((hrx q).trans (hrx q').symm) h').1
  have hcard := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← hk] at hcard
  have hpos : 0 < k := by rw [hk]; exact Fintype.card_pos_iff.mpr ⟨x⟩
  omega

/-- **Proposition 15**, first statement. No symbol is the last symbol of two paths. -/
theorem IsBlockChain.last_inj [DecidableEq α] (hP : IsBlockChain k P) (hk : k = Fintype.card α)
    {q q' : ℕ} (hq : q < k) (hq' : q' < k) (h : P q (k - 1) = P q' (k - 1)) : q = q' := by
  have hsurj : Function.Surjective (fun q : Fin k => P q (k - 1)) := fun x => by
    obtain ⟨q, hq, h⟩ := hP.exists_last hk x
    exact ⟨⟨q, hq⟩, h⟩
  have hbij := (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨hsurj, by rw [Fintype.card_fin, hk]⟩
  exact Fin.mk.inj (hbij.1 (a₁ := ⟨q, hq⟩) (a₂ := ⟨q', hq'⟩) h)

variable [NeZero k]

/-- **Proposition 15**, second statement. The cyclic word of a chain is a de Bruijn sequence
of order `2`. -/
theorem IsBlockChain.isDeBruijn [DecidableEq α] (hP : IsBlockChain k P)
    (hk : k = Fintype.card α) : (blockWord k P).IsDeBruijn 2 := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  refine CyclicWord.isDeBruijn_of_injective _ (by rw [hk, sq]) ?_
  intro i j hij
  have h0 : blockWord k P i = blockWord k P j := by
    have := congrFun hij (0 : Fin 2)
    simpa using this
  have h1 : blockWord k P (i + 1) = blockWord k P (j + 1) := by
    have := congrFun hij (1 : Fin 2)
    simpa using this
  rw [blockWord_succ hP, blockWord_succ hP] at h1
  have hi := ZMod.val_lt i
  have hj := ZMod.val_lt j
  have hqi : i.val / k < k := Nat.div_lt_of_lt_mul hi
  have hqj : j.val / k < k := Nat.div_lt_of_lt_mul hj
  have hri : i.val % k < k := Nat.mod_lt _ hkpos
  have hrj : j.val % k < k := Nat.mod_lt _ hkpos
  have h0' : P (i.val / k) (i.val % k) = P (j.val / k) (j.val % k) := h0
  have key : i.val / k = j.val / k ∧ i.val % k = j.val % k := by
    by_cases hi1 : i.val % k + 1 < k
    · by_cases hj1 : j.val % k + 1 < k
      · rw [ite_eq_left hi1, ite_eq_left hj1] at h1
        exact hP.arcs _ hqi _ hqj _ _ hi1 hj1 h0' h1
      · rw [ite_eq_left hi1, ite_eq_right hj1] at h1
        have hj2 : j.val % k = k - 1 := by omega
        rw [hj2] at h0'
        have := hP.inj _ hqi _ hri _ hi1 (h0'.trans h1.symm)
        omega
    · by_cases hj1 : j.val % k + 1 < k
      · rw [ite_eq_right hi1, ite_eq_left hj1] at h1
        have hi2 : i.val % k = k - 1 := by omega
        rw [hi2] at h0'
        have := hP.inj _ hqj _ hrj _ hj1 (h0'.symm.trans h1)
        omega
      · rw [ite_eq_right hi1, ite_eq_right hj1] at h1
        exact ⟨hP.last_inj hk hqi hqj h1, by omega⟩
  apply ZMod.val_injective
  rw [← Nat.div_add_mod' i.val k, ← Nat.div_add_mod' j.val k, key.1, key.2]

/-- **Proposition 15**, third statement. For `k ≥ 2`, the cyclic word of a chain has discrepancy `2`. A
whole path has one symbol `a` and one symbol `c`, so every partial sum of the weights is
`-1`, `0` or `1`. -/
theorem IsBlockChain.disc_eq [DecidableEq α] (hP : IsBlockChain k P) (hk : k = Fintype.card α)
    (hk2 : 2 ≤ k) : (blockWord k P).disc = 2 := by
  refine le_antisymm ?_ ((hP.isDeBruijn hk).le_disc (hk ▸ hk2))
  have hkpos : 0 < k := by omega
  refine CyclicWord.disc_le_of_psum _ 2 fun a c hac s t _ _ => ?_
  -- the sum over a whole path is `0`
  have hblock : ∀ q < k, ∑ j ∈ range k, wt a c (P q j) = 0 := by
    intro q hq
    have hinj : Function.Injective (fun r : Fin k => P q r) := fun r r' h =>
      Fin.ext (hP.inj q hq r r.isLt r' r'.isLt h)
    have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [Fintype.card_fin, hk]⟩
    rw [← Fin.sum_univ_eq_sum_range (fun j => wt a c (P q j)) k,
      hbij.sum_comp (fun b => wt a c b), sum_wt hac (fun u => u)]
    ring
  -- the partial sums at the ends of the paths are `0`
  have hS : ∀ q : ℕ, ∑ j ∈ range (q * k), wt a c (blockWord k P (j : ℕ)) = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * k = q * k + k by ring, sum_range_add, ih, zero_add]
      rw [← hblock (q % k) (Nat.mod_lt _ hkpos)]
      refine sum_congr rfl fun j hj => ?_
      rw [blockWord_natCast q j (mem_range.mp hj)]
  -- every partial sum is `-1`, `0` or `1`
  have hB : ∀ t : ℕ, -1 ≤ ∑ j ∈ range t, wt a c (blockWord k P (j : ℕ)) ∧
      ∑ j ∈ range t, wt a c (blockWord k P (j : ℕ)) ≤ 1 := by
    intro t
    have hr : t % k < k := Nat.mod_lt _ hkpos
    rw [← Nat.div_add_mod' t k, sum_range_add, hS, zero_add]
    have e : ∑ j ∈ range (t % k), wt a c (blockWord k P ((t / k * k + j : ℕ) : ZMod (k * k)))
        = ∑ j ∈ range (t % k), wt a c (P (t / k % k) j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [blockWord_natCast _ j (by have := mem_range.mp hj; omega)]
    rw [e]
    exact abs_sum_range_wt_le (P (t / k % k))
      (hP.inj _ (Nat.mod_lt _ hkpos)) a c hr.le
  have h1 := (hB t).2
  have h2 := (hB s).1
  push_cast
  linarith

end chain

end DeBruijn
