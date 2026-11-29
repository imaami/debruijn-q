module

public import DeBruijn.Blocks

/-!
# Chains (Section 4.1 of the paper)

`IsPathChain ps` is the definition of a chain from the paper: a list of `k` paths on the `k`
symbols, such that (a) every path starts with the last symbol of the path before it,
cyclically, and (b) no arc occurs twice. The paper states (b) as "every arc is an arc of
exactly one path" and notes that it suffices that no arc occurs twice, because the paths have
as many arcs together as there are arcs.

`IsPathChain.isDeBruijn` and `IsPathChain.disc_eq` are Proposition 15 (`prop:blocks`) for the
cyclic word `P_0 P_1 ⋯ P_{k-1}`, which is `cyc ps.flatten _`.
-/

@[expose] public section

namespace DeBruijn

open Finset

variable {α : Type*}

/-- The arcs of a path: the pairs of successive symbols, in their order. -/
def arcs (p : List α) : List (α × α) := p.zip p.tail

@[simp] theorem arcs_nil : arcs ([] : List α) = [] := rfl

@[simp] theorem arcs_singleton (a : α) : arcs [a] = [] := rfl

@[simp] theorem arcs_cons_cons (a b : α) (l : List α) :
    arcs (a :: b :: l) = (a, b) :: arcs (b :: l) := rfl

theorem length_arcs (p : List α) : (arcs p).length = p.length - 1 := by
  simp [arcs]

theorem getElem_arcs (p : List α) (i : ℕ) (h : i < (arcs p).length) :
    (arcs p)[i] = (p[i]'(by rw [length_arcs] at h; omega),
      p[i + 1]'(by rw [length_arcs] at h; omega)) := by
  simp [arcs]

/-- The arcs of a path are the pairs of its entries at two successive places. -/
theorem mem_arcs_iff {p : List α} {u v : α} :
    (u, v) ∈ arcs p ↔ ∃ (i : ℕ) (h : i + 1 < p.length), p[i] = u ∧ p[i + 1] = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [getElem_arcs] at h
    have hi' : i + 1 < p.length := by rw [length_arcs] at hi; omega
    exact ⟨i, hi', (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨i, by rw [length_arcs]; omega, ?_⟩
    rw [getElem_arcs, h1, h2]

/-- **Definition 14.** A chain on the alphabet `α` of `k` symbols: a list of `k` paths, each
with all `k` symbols, such that
(a) every path starts with the last symbol of the path before it, and the first path with the
last symbol of the last path, and
(b) no arc occurs twice in the paths. -/
structure IsPathChain [Fintype α] (ps : List (List α)) : Prop where
  length_eq : ps.length = Fintype.card α
  path : ∀ p ∈ ps, p.Nodup ∧ p.length = Fintype.card α
  link : ps.IsChain (fun p q => p.getLast? = q.head?)
  close : ∀ p ∈ ps.getLast?, ∀ q ∈ ps.head?, p.getLast? = q.head?
  arcs_nodup : (ps.flatMap arcs).Nodup

theorem isPathChain_iff [Fintype α] (ps : List (List α)) :
    IsPathChain ps ↔ ps.length = Fintype.card α ∧
      (∀ p ∈ ps, p.Nodup ∧ p.length = Fintype.card α) ∧
      ps.IsChain (fun p q => p.getLast? = q.head?) ∧
      (∀ p ∈ ps.getLast?, ∀ q ∈ ps.head?, p.getLast? = q.head?) ∧
      (ps.flatMap arcs).Nodup :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

instance [Fintype α] [DecidableEq α] (ps : List (List α)) : Decidable (IsPathChain ps) :=
  decidable_of_iff _ (isPathChain_iff ps).symm

/-- The symbol at the place `r` of the path `q` of a list of paths. -/
def blocks [Inhabited α] (ps : List (List α)) (q r : ℕ) : α := (ps.getD q []).getD r default

theorem blocks_eq [Inhabited α] (ps : List (List α)) {q r : ℕ} (hq : q < ps.length)
    (hr : r < (ps[q]).length) : blocks ps q r = (ps[q])[r] := by
  unfold blocks
  have h1 : ps.getD q [] = ps[q] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]

/-- The entries of the concatenation of paths of the same length `k`. -/
theorem getElem?_flatten_uniform {k : ℕ} :
    ∀ (ps : List (List α)), (∀ p ∈ ps, p.length = k) → ∀ (q r : ℕ), r < k →
      ps.flatten[q * k + r]? = (ps.getD q [])[r]?
  | [], _, q, r, _ => by simp
  | p :: ps, h, 0, r, hr => by
      have hp : p.length = k := h p (by simp)
      simp [List.getElem?_append_left (by omega : r < p.length)]
  | p :: ps, h, q + 1, r, hr => by
      have hp : p.length = k := h p (by simp)
      have ih := getElem?_flatten_uniform ps (fun p' hp' => h p' (by simp [hp'])) q r hr
      have e : (q + 1) * k + r - p.length = q * k + r := by rw [hp, Nat.succ_mul]; omega
      rw [List.flatten_cons, List.getElem?_append_right (by rw [hp, Nat.succ_mul]; omega), e, ih]
      simp

section chain

variable [Fintype α] {ps : List (List α)}

theorem IsPathChain.length_flatten (hc : IsPathChain ps) :
    ps.flatten.length = Fintype.card α * Fintype.card α := by
  rw [List.length_flatten, List.sum_eq_length_nsmul _ (Fintype.card α), List.length_map,
    hc.length_eq, smul_eq_mul]
  intro n hn
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
  exact (hc.path p hp).2

/-- A chain as a list of paths gives a chain in the sense of blocks. -/
theorem IsPathChain.isBlockChain [Inhabited α] (hc : IsPathChain ps) :
    IsBlockChain (Fintype.card α) (blocks ps) := by
  have hlen : ∀ q, q < Fintype.card α → q < ps.length := fun q hq => by
    rw [hc.length_eq]; exact hq
  have hp : ∀ q (hq : q < ps.length), (ps[q]).Nodup ∧ (ps[q]).length = Fintype.card α :=
    fun q hq => hc.path _ (List.getElem_mem hq)
  have hb : ∀ q r (hq : q < ps.length) (hr : r < Fintype.card α),
      blocks ps q r = (ps[q])[r]'(by rw [(hp q hq).2]; exact hr) :=
    fun q r hq hr => blocks_eq ps hq _
  have hlast : ∀ q (hq : q < ps.length), (ps[q]).getLast? =
      some (blocks ps q (Fintype.card α - 1)) := by
    intro q hq
    have hpos : 0 < Fintype.card α := by have := hc.length_eq; omega
    rw [List.getLast?_eq_getElem?, (hp q hq).2,
      List.getElem?_eq_getElem (by rw [(hp q hq).2]; omega), hb q _ hq (by omega)]
  have hhead : ∀ q (hq : q < ps.length), (ps[q]).head? = some (blocks ps q 0) := by
    intro q hq
    have hpos : 0 < Fintype.card α := by have := hc.length_eq; omega
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [(hp q hq).2]; omega),
      hb q _ hq hpos]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq r hr r' hr' h
    have hq' := hlen q hq
    rw [hb q r hq' hr, hb q r' hq' hr'] at h
    exact (List.Nodup.getElem_inj_iff (hp q hq').1).mp h
  · intro q hq
    have hq' := hlen q hq
    have hpos : 0 < Fintype.card α := by omega
    have hmod : (q + 1) % Fintype.card α < Fintype.card α := Nat.mod_lt _ hpos
    have hR : (ps[q]).getLast? = (ps[(q + 1) % Fintype.card α]'(hlen _ hmod)).head? := by
      by_cases h : q + 1 < Fintype.card α
      · have h1 := List.isChain_iff_getElem.mp hc.link q (by rw [hc.length_eq]; exact h)
        simp only [Nat.mod_eq_of_lt h]
        exact h1
      · have hq1 : q + 1 = ps.length := by rw [hc.length_eq]; omega
        have h0 : (q + 1) % Fintype.card α = 0 := by
          rw [hq1, hc.length_eq, Nat.mod_self]
        have h1 : ps.getLast? = some (ps[q]) := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          simp only [← hq1, Nat.add_sub_cancel]
        have h2 : ps.head? = some (ps[0]'(by omega)) := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp only [h0]
        exact hc.close _ h1 _ h2
    rw [hlast q hq', hhead _ (hlen _ hmod)] at hR
    exact (Option.some.inj hR).symm
  · intro q hq q' hq' r r' hr hr' h1 h2
    have hq1 := hlen q hq
    have hq1' := hlen q' hq'
    rw [hb q r hq1 (by omega), hb q' r' hq1' (by omega)] at h1
    rw [hb q (r + 1) hq1 hr, hb q' (r' + 1) hq1' hr'] at h2
    have hm : ((ps[q])[r]'(by rw [(hp q hq1).2]; omega),
        (ps[q])[r + 1]'(by rw [(hp q hq1).2]; omega)) ∈ arcs (ps[q]) :=
      mem_arcs_iff.mpr ⟨r, by rw [(hp q hq1).2]; omega, rfl, rfl⟩
    have hm' : ((ps[q])[r]'(by rw [(hp q hq1).2]; omega),
        (ps[q])[r + 1]'(by rw [(hp q hq1).2]; omega)) ∈ arcs (ps[q']) :=
      mem_arcs_iff.mpr ⟨r', by rw [(hp q' hq1').2]; omega, h1.symm, h2.symm⟩
    have hpair := (List.nodup_flatMap.mp hc.arcs_nodup).2
    rw [List.pairwise_iff_getElem] at hpair
    have hqq : q = q' := by
      rcases Nat.lt_trichotomy q q' with hlt | heq | hgt
      · exact absurd hm' (hpair q q' hq1 hq1' hlt hm)
      · exact heq
      · exact absurd hm (hpair q' q hq1' hq1 hgt hm')
    subst hqq
    exact ⟨rfl, (List.Nodup.getElem_inj_iff (hp q hq1).1).mp h1⟩

variable [NeZero (Fintype.card α)]

/-- The cyclic word `P_0 P_1 ⋯ P_{k-1}` of a chain is the word of its blocks. -/
theorem IsPathChain.cyc_flatten [Inhabited α] (hc : IsPathChain ps) :
    cyc ps.flatten hc.length_flatten = blockWord (Fintype.card α) (blocks ps) := by
  funext i
  have hpos : 0 < Fintype.card α := Nat.pos_of_ne_zero (NeZero.ne _)
  have hi := ZMod.val_lt i
  have hq : i.val / Fintype.card α < Fintype.card α := Nat.div_lt_of_lt_mul hi
  have hr : i.val % Fintype.card α < Fintype.card α := Nat.mod_lt _ hpos
  have hq' : i.val / Fintype.card α < ps.length := by rw [hc.length_eq]; exact hq
  have hlen : (ps[i.val / Fintype.card α]).length = Fintype.card α :=
    (hc.path _ (List.getElem_mem hq')).2
  have h1 := getElem?_flatten_uniform ps (fun p hp => (hc.path p hp).2)
    (i.val / Fintype.card α) (i.val % Fintype.card α) hr
  rw [Nat.div_add_mod', List.getElem?_eq_getElem (by rw [hc.length_flatten]; exact hi),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq', Option.getD_some,
    List.getElem?_eq_getElem (by rw [hlen]; exact hr)] at h1
  show ps.flatten[i.val]'_ = blocks ps _ _
  rw [Option.some.inj h1, blocks_eq ps hq' (by rw [hlen]; exact hr)]

/-- **Proposition 15** (`prop:blocks`). The cyclic word `P_0 P_1 ⋯ P_{k-1}` of a chain is a
de Bruijn sequence of order `2`. -/
theorem IsPathChain.isDeBruijn [DecidableEq α] (hc : IsPathChain ps) :
    CyclicWord.IsDeBruijn (cyc ps.flatten hc.length_flatten) 2 := by
  have : Inhabited α := ⟨(Fintype.card_pos_iff.mp
    (Nat.pos_of_ne_zero (NeZero.ne (Fintype.card α)))).some⟩
  rw [hc.cyc_flatten]
  exact hc.isBlockChain.isDeBruijn rfl

/-- **Proposition 15** (`prop:blocks`). The cyclic word `P_0 P_1 ⋯ P_{k-1}` of a chain on at
least two symbols has discrepancy `2`. -/
theorem IsPathChain.disc_eq [DecidableEq α] (hc : IsPathChain ps) (hk : 2 ≤ Fintype.card α) :
    CyclicWord.disc (cyc ps.flatten hc.length_flatten) = 2 := by
  have : Inhabited α := ⟨(Fintype.card_pos_iff.mp
    (Nat.pos_of_ne_zero (NeZero.ne (Fintype.card α)))).some⟩
  rw [hc.cyc_flatten]
  exact hc.isBlockChain.disc_eq rfl hk

end chain

/-- A chain on `k ≥ 2` symbols gives a `k`-ary de Bruijn sequence of order `2` with
discrepancy `2`. -/
theorem exists_disc_two_of_chain {k : ℕ} (hk : 2 ≤ k) {ps : List (List (Fin k))}
    (hc : IsPathChain ps) :
    ∃ x : CyclicWord (Fin k) (k ^ 2), x.IsDeBruijn 2 ∧ x.disc = 2 := by
  have : NeZero k := ⟨by omega⟩
  have : Inhabited (Fin k) := ⟨0⟩
  have hb : IsBlockChain k (blocks ps) := by
    have h := hc.isBlockChain
    rwa [Fintype.card_fin] at h
  have h : ∃ x : CyclicWord (Fin k) (k * k), x.IsDeBruijn 2 ∧ x.disc = 2 :=
    ⟨blockWord k (blocks ps), hb.isDeBruijn (Fintype.card_fin k).symm,
      hb.disc_eq (Fintype.card_fin k).symm hk⟩
  rwa [← sq] at h

end DeBruijn
