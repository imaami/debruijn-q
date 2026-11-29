module

public import DeBruijn.Graph
public import DeBruijn.UpperBound

/-!
# The lower bound (Section 3.4 of the paper) and Theorem 1

`exists_deBruijn_with_factor` is Proposition 11 (`prop:lower`): an Euler circuit of the edges
of positive score from the vertex `v* = c^(m-h) a^h`, followed by an Euler circuit of the
other edges from the same vertex, gives a de Bruijn sequence of order `n = m + 1` with a
factor that has `D k n` more symbols `a` than symbols `c`. Here `h = ⌊n/2⌋`.

`max_discrepancy` is Theorem 1 (`thm:max`).
-/

@[expose] public section

namespace DeBruijn

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The edges of positive score: the set `E_+` of the paper. -/
abbrev Epos (a c : α) (m : ℕ) : Finset (Fin (m + 1) → α) := univ.filter fun w => 0 < score a c w

/-- The edges of score at most `0`: the set `E_≤` of the paper. -/
abbrev Enonpos (a c : α) (m : ℕ) : Finset (Fin (m + 1) → α) :=
  univ.filter fun w => score a c w ≤ 0

/-- The vertex `v* = c^(m-h) a^h` of Proposition 11, where `h = ⌊(m+1)/2⌋`. -/
def vstar (a c : α) (m : ℕ) : Fin m → α := fun s => if s.val + (m + 1) / 2 < m then c else a

/-- The edge `v* b` out of the vertex `v*`. -/
def estar (a c : α) (m : ℕ) (b : α) : Fin (m + 1) → α := Fin.snoc (vstar a c m) b

omit [DecidableEq α] [Fintype α] in
theorem init_estar (a c : α) (m : ℕ) (b : α) : Fin.init (estar a c m b) = vstar a c m :=
  Fin.init_snoc _ _

omit [Fintype α] in
theorem score_estar (a c : α) (m : ℕ) (b : α) :
    score a c (estar a c m b) = score a c (vstar a c m) + wt a c b :=
  score_snoc a c _ b

theorem sum_range_ite_lt (d h : ℕ) :
    ∑ i ∈ range (d + h), (if i < d then (-1 : ℤ) else 1) = (h : ℤ) - d := by
  rw [sum_range_add]
  have h1 : ∑ i ∈ range d, (if i < d then (-1 : ℤ) else 1) = -d := by
    rw [sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))]; simp
  have h2 : ∑ i ∈ range h, (if d + i < d then (-1 : ℤ) else 1) = h := by
    rw [sum_congr rfl (fun i _ => ite_eq_right (by omega))]; simp
  rw [h1, h2]; ring

omit [Fintype α] in
/-- The score of `v*` is `2h - m`, which is `0` or `1`. -/
theorem score_vstar {a c : α} (hac : a ≠ c) (m : ℕ) :
    score a c (vstar a c m) = 2 * (((m + 1) / 2 : ℕ) : ℤ) - m := by
  obtain ⟨d, hd⟩ : ∃ d, d + (m + 1) / 2 = m := ⟨m - (m + 1) / 2, by omega⟩
  have h1 : ∀ i : ℕ, wt a c (if i + (m + 1) / 2 < m then c else a) = if i < d then -1 else 1 := by
    intro i
    by_cases h : i + (m + 1) / 2 < m
    · rw [ite_eq_left h, ite_eq_left (by omega), wt_self_right hac]
    · rw [ite_eq_right h, ite_eq_right (by omega), wt_self_left hac]
  have h2 := sum_range_ite_lt d ((m + 1) / 2)
  rw [hd] at h2
  have h3 := Fin.sum_univ_eq_sum_range (fun i => wt a c (if i + (m + 1) / 2 < m then c else a)) m
  have h4 : (m : ℤ) = d + ((m + 1) / 2 : ℕ) := by exact_mod_cast hd.symm
  show ∑ s : Fin m, wt a c (if s.val + (m + 1) / 2 < m then c else a) = _
  rw [h3, sum_congr rfl (fun i _ => h1 i), h2]
  linarith

omit [Fintype α] in
theorem wt_swap (a c b : α) : wt a c (Equiv.swap a c b) = -wt a c b := by
  unfold wt
  by_cases h1 : b = a
  · subst h1
    rw [Equiv.swap_apply_left]
    by_cases h2 : b = c
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · by_cases h2 : b = c
    · subst h2
      rw [Equiv.swap_apply_right]
      simp [h1, Ne.symm h1]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [h1, h2]

omit [Fintype α] in
theorem score_swap (a c : α) {n : ℕ} (w : Fin n → α) :
    score a c (fun i => Equiv.swap a c (w i)) = -score a c w := by
  simp [score, wt_swap]

/-- Exchanging `a` and `c` maps the words of positive score to words of negative score, so at
least half of the words have a score of at most `0`. -/
theorem card_Epos_le (a c : α) (m : ℕ) : (Epos a c m).card ≤ (Enonpos a c m).card := by
  refine card_le_card_of_injOn (fun w i => Equiv.swap a c (w i)) ?_ ?_
  · intro w hw
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
    rw [score_swap]; linarith
  · intro w _ w' _ h
    funext i
    exact (Equiv.swap a c).injective (congrFun h i)

/-- **Lemma 10** and Euler's theorem for `E_+`: an Euler circuit of the edges of positive score
that begins with the edge `v* a`; it ends in `v*`. -/
theorem exists_circuit_pos {a c : α} (hac : a ≠ c) (m : ℕ) :
    ∃ l : List (Fin (m + 1) → α),
      (estar a c m a :: l).Nodup ∧
      (estar a c m a :: l).toFinset = Epos a c m ∧
      (estar a c m a :: l).IsChain (fun e f => Fin.tail e = Fin.init f) ∧
      Fin.tail ((estar a c m a :: l).getLast (List.cons_ne_nil _ _)) = vstar a c m := by
  have hmem : estar a c m a ∈ Epos a c m := by
    rw [mem_filter, score_estar, wt_self_left hac, score_vstar hac m]
    refine ⟨mem_univ _, ?_⟩
    have h1 : m ≤ 2 * ((m + 1) / 2) := by omega
    have h2 : (m : ℤ) ≤ 2 * (((m + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast h1
    linarith
  have hφ : ∀ e ∈ Epos a c m, push a e ∈ Epos a c m := by
    intro e he
    rw [mem_filter] at he ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [score_push, wt_self_left hac]
    linarith [he.2, wt_le_one a c (e 0)]
  have hlink : ∀ e ∈ Epos a c m, Fin.tail e = Fin.init (push a e) :=
    fun e _ => (init_push a e).symm
  have hr : ∀ e ∈ Epos a c m, (push a)^[m + 1] e = fun _ => a := fun e _ => push_iterate a e
  obtain ⟨l, h1, h2, h3, h4⟩ := exists_euler_circuit (src := Fin.init) (dst := Fin.tail)
    (Epos a c m) (balanced a c (fun s => 0 < s))
    (cut_of_iterate Fin.init Fin.tail (Epos a c m) (push a) hφ hlink (fun _ => a) (m + 1) hr) hmem
  exact ⟨l, h1, h2, h3, by rw [h4, init_estar]⟩

/-- **Lemma 10** and Euler's theorem for `E_≤`: an Euler circuit of the edges of score at most
`0` that begins with the edge `v* c`; it ends in `v*`. -/
theorem exists_circuit_nonpos {a c : α} (hac : a ≠ c) (m : ℕ) :
    ∃ l : List (Fin (m + 1) → α),
      (estar a c m c :: l).Nodup ∧
      (estar a c m c :: l).toFinset = Enonpos a c m ∧
      (estar a c m c :: l).IsChain (fun e f => Fin.tail e = Fin.init f) ∧
      Fin.tail ((estar a c m c :: l).getLast (List.cons_ne_nil _ _)) = vstar a c m := by
  have hmem : estar a c m c ∈ Enonpos a c m := by
    rw [mem_filter, score_estar, wt_self_right hac, score_vstar hac m]
    refine ⟨mem_univ _, ?_⟩
    have h1 : 2 * ((m + 1) / 2) ≤ m + 1 := by omega
    have h2 : 2 * (((m + 1) / 2 : ℕ) : ℤ) ≤ (m : ℤ) + 1 := by exact_mod_cast h1
    linarith
  have hφ : ∀ e ∈ Enonpos a c m, push c e ∈ Enonpos a c m := by
    intro e he
    rw [mem_filter] at he ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [score_push, wt_self_right hac]
    linarith [he.2, neg_one_le_wt a c (e 0)]
  have hlink : ∀ e ∈ Enonpos a c m, Fin.tail e = Fin.init (push c e) :=
    fun e _ => (init_push c e).symm
  have hr : ∀ e ∈ Enonpos a c m, (push c)^[m + 1] e = fun _ => c := fun e _ => push_iterate c e
  obtain ⟨l, h1, h2, h3, h4⟩ := exists_euler_circuit (src := Fin.init) (dst := Fin.tail)
    (Enonpos a c m) (balanced a c (fun s => s ≤ 0))
    (cut_of_iterate Fin.init Fin.tail (Enonpos a c m) (push c) hφ hlink (fun _ => c) (m + 1) hr)
    hmem
  exact ⟨l, h1, h2, h3, by rw [h4, init_estar]⟩

/-- **Proposition 11** (`prop:lower`). For two different symbols `a` and `c` there is a de
Bruijn sequence of order `m + 1` with a factor that has `D k (m + 1)` more symbols `a` than
symbols `c`. -/
theorem exists_deBruijn_with_factor {a c : α} (hac : a ≠ c) (m : ℕ) :
    ∃ x : CyclicWord α (Fintype.card α ^ (m + 1)), x.IsDeBruijn (m + 1) ∧
      ∃ (i : ZMod (Fintype.card α ^ (m + 1))) (ℓ : ℕ), 1 ≤ ℓ ∧ ℓ ≤ Fintype.card α ^ (m + 1) ∧
        (x.count i ℓ a : ℤ) - x.count i ℓ c = D (Fintype.card α) (m + 1) := by
  obtain ⟨lp, hp1, hp2, hp3, hp4⟩ := exists_circuit_pos hac m
  obtain ⟨lm, hm1, hm2, hm3, hm4⟩ := exists_circuit_nonpos hac m
  have hk : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨a, c, hac⟩
  have : NeZero (Fintype.card α ^ (m + 1)) := ⟨pow_ne_zero _ (by omega)⟩
  -- the two circuits together are an Euler circuit of the whole graph
  let L : List (Fin (m + 1) → α) := (estar a c m a :: lp) ++ (estar a c m c :: lm)
  have hLnd : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨hp1, hm1, ?_⟩
    intro x hx y hy hxy
    have hx' : x ∈ Epos a c m := by rw [← hp2]; exact List.mem_toFinset.mpr hx
    have hy' : y ∈ Enonpos a c m := by rw [← hm2]; exact List.mem_toFinset.mpr hy
    rw [mem_filter] at hx' hy'
    rw [hxy] at hx'
    linarith [hx'.2, hy'.2]
  have hLfin : L.toFinset = univ := by
    rw [List.toFinset_append, hp2, hm2]
    ext w
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact lt_or_ge 0 (score a c w)
  have hLlen : L.length = Fintype.card α ^ (m + 1) := by
    rw [← List.toFinset_card_of_nodup hLnd, hLfin, card_univ, Fintype.card_pi_const]
  have hLchain : L.IsChain (fun e f => Fin.tail e = Fin.init f) := by
    rw [List.isChain_append]
    refine ⟨hp3, hm3, ?_⟩
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil (estar a c m a) lp), Option.mem_def,
      Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    rw [hp4, init_estar]
  have hLclose : ∀ hl : L ≠ [], Fin.tail (L.getLast hl) = Fin.init (L.head hl) := by
    intro hl
    have h1 : L.getLast hl = (estar a c m c :: lm).getLast (List.cons_ne_nil _ lm) :=
      List.getLast_append_right (List.cons_ne_nil _ lm)
    have h2 : L.head hl = estar a c m a := rfl
    rw [h1, h2, hm4, init_estar]
  -- the closed walk and its labels
  let e : ZMod (Fintype.card α ^ (m + 1)) → (Fin (m + 1) → α) := cyc L hLlen
  have he : ∀ i, Fin.tail (e i) = Fin.init (e (i + 1)) := cyc_link L hLlen hLchain hLclose
  have hbij : Function.Bijective e := by
    refine ⟨cyc_injective L hLlen hLnd, fun w => ?_⟩
    have hw : w ∈ univ.image (cyc L hLlen) := by rw [image_cyc, hLfin]; exact mem_univ w
    obtain ⟨i, -, hi⟩ := mem_image.mp hw
    exact ⟨i, hi⟩
  have hposN : 0 < Fintype.card α ^ (m + 1) := Nat.pos_of_ne_zero (NeZero.ne _)
  have he0 : e 0 = estar a c m a := by
    have h := cyc_natCast L hLlen (j := 0) hposN
    rw [Nat.cast_zero] at h
    exact h
  have hLlen' : L.length = (lp.length + 1) + (lm.length + 1) := by
    simp only [L, List.length_append, List.length_cons]
  refine ⟨fun i => e i (Fin.last m), isDeBruijn_of_closed_walk e he hbij,
    -(((m + 1) / 2 : ℕ) : ZMod (Fintype.card α ^ (m + 1))), (m + 1) / 2 + (lp.length + 1),
    by omega, ?_, ?_⟩
  · -- the factor is not longer than the sequence
    have hcp : (Epos a c m).card = lp.length + 1 := by
      rw [← hp2, List.toFinset_card_of_nodup hp1, List.length_cons]
    have hcm : (Enonpos a c m).card = lm.length + 1 := by
      rw [← hm2, List.toFinset_card_of_nodup hm1, List.length_cons]
    have hle := card_Epos_le a c m
    rw [hcp, hcm] at hle
    have h2 : 2 ^ (m + 1) ≤ Fintype.card α ^ (m + 1) := Nat.pow_le_pow_left hk (m + 1)
    have h3 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    omega
  · rw [CyclicWord.count_sub_count, sum_range_add]
    -- the first `h` symbols of the factor are `a`: they are the last symbols of `v*`
    have hA : ∀ j ∈ range ((m + 1) / 2),
        wt a c (e (-(((m + 1) / 2 : ℕ) : ZMod (Fintype.card α ^ (m + 1))) + (j : ℕ))
          (Fin.last m)) = 1 := by
      intro j hj
      have hj' := mem_range.mp hj
      obtain ⟨t, ht⟩ : ∃ t, t + j + 1 = (m + 1) / 2 := ⟨(m + 1) / 2 - 1 - j, by omega⟩
      have htm : t < m := by omega
      have hpos : -(((m + 1) / 2 : ℕ) : ZMod (Fintype.card α ^ (m + 1))) + (j : ℕ)
          = -1 - (t : ℕ) := by
        rw [← ht]; push_cast; ring
      have hs := closed_walk_apply e he t (-1) ⟨(m - 1 - t) + 1, by omega⟩ (by simp only; omega)
      have h1 : e (-1) ⟨(m - 1 - t) + 1, by omega⟩ = Fin.tail (e (-1)) ⟨m - 1 - t, by omega⟩ := rfl
      have h2 := he (-1)
      rw [neg_add_cancel, he0] at h2
      have h3 : vstar a c m ⟨m - 1 - t, by omega⟩ = a := by
        unfold vstar
        rw [ite_eq_right]
        simp only
        omega
      rw [hpos, ← hs, h1, h2, init_estar, h3, wt_self_left hac]
    -- the other symbols are the labels of the circuit of `E_+`
    have hwalk : ∀ i, Fin.tail (cyc (estar a c m a :: lp) (List.length_cons) i) =
        Fin.init (cyc (estar a c m a :: lp) (List.length_cons) (i + 1)) :=
      cyc_link (estar a c m a :: lp) (List.length_cons) hp3
        (fun hl => by rw [hp4]; exact (init_estar a c m a).symm)
    have hB : ∑ j ∈ range (lp.length + 1),
        wt a c (e (-(((m + 1) / 2 : ℕ) : ZMod (Fintype.card α ^ (m + 1))) +
          (((m + 1) / 2 + j : ℕ) : ZMod (Fintype.card α ^ (m + 1)))) (Fin.last m)) =
        ∑ i : ZMod (lp.length + 1), wt a c (cyc (estar a c m a :: lp) (List.length_cons) i (Fin.last m)) := by
      rw [sum_zmod_eq_sum_range]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      have e1 : -(((m + 1) / 2 : ℕ) : ZMod (Fintype.card α ^ (m + 1))) +
          (((m + 1) / 2 + j : ℕ) : ZMod (Fintype.card α ^ (m + 1))) = (j : ℕ) := by
        push_cast; ring
      have hjN : j < Fintype.card α ^ (m + 1) := by rw [← hLlen, hLlen']; omega
      have e2 : e (j : ℕ) = L[j]'(hLlen ▸ hjN) := cyc_natCast L hLlen hjN
      rw [e1, e2, cyc_natCast (estar a c m a :: lp) (List.length_cons) hj']
      congr 2
      exact congrFun (List.getElem_append_left (as := estar a c m a :: lp)
        (bs := estar a c m c :: lm) (show j < (estar a c m a :: lp).length from hj'))
        (Fin.last m)
    have hsum := sum_score_closed_walk (cyc (estar a c m a :: lp) (List.length_cons)) hwalk a c
    rw [sum_cyc (estar a c m a :: lp) (List.length_cons) hp1 (score a c), hp2] at hsum
    have hpos_sum : ∑ w ∈ Epos a c m, score a c w = ∑ w : Fin (m + 1) → α, max (score a c w) 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun w _ => ?_
      split_ifs with hw
      · exact (max_eq_left hw.le).symm
      · exact (max_eq_right (not_lt.mp hw)).symm
    rw [hpos_sum, sum_pos_score hac (m + 1)] at hsum
    have hm1 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hC := mul_left_cancel₀ hm1 hsum
    rw [sum_congr rfl hA, hB, ← hC, D_cast hac]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    ring

/-- A de Bruijn sequence of order `m + 1` with the discrepancy `D k (m + 1)`: the lower bound
together with the upper bound. -/
theorem exists_isDeBruijn_disc_eq {a c : α} (hac : a ≠ c) (m : ℕ) :
    ∃ x : CyclicWord α (Fintype.card α ^ (m + 1)),
      x.IsDeBruijn (m + 1) ∧ x.disc = D (Fintype.card α) (m + 1) := by
  have hk : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨a, c, hac⟩
  have : NeZero (Fintype.card α ^ (m + 1)) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨x, hx, i, ℓ, h1, h2, h3⟩ := exists_deBruijn_with_factor hac m
  refine ⟨x, hx, le_antisymm (hx.disc_le (Nat.succ_pos m)) ?_⟩
  have h4 := x.le_disc i h1 h2 a c
  have h5 : (x.count i ℓ a : ℤ) ≤ x.count i ℓ c + x.disc := by exact_mod_cast h4
  have h6 : (D (Fintype.card α) (m + 1) : ℤ) ≤ x.disc := by linarith
  exact_mod_cast h6

/-- **Theorem 1** (`thm:max`). For all `k ≥ 2` and `n ≥ 1` the largest discrepancy of a
`k`-ary de Bruijn sequence of order `n` is `D k n`: every such sequence has discrepancy at
most `D k n`, and one of them has discrepancy `D k n`. -/
theorem max_discrepancy (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (∀ x : CyclicWord (Fin k) (k ^ n), x.IsDeBruijn n → x.disc ≤ D k n) ∧
      ∃ x : CyclicWord (Fin k) (k ^ n), x.IsDeBruijn n ∧ x.disc = D k n := by
  have : NeZero (k ^ n) := ⟨pow_ne_zero _ (by omega)⟩
  constructor
  · intro x hx
    have h := hx.disc_le hn
    rwa [Fintype.card_fin] at h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hac : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have h := exists_isDeBruijn_disc_eq hac m
    rwa [Fintype.card_fin] at h

end DeBruijn
