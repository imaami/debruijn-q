import DeBruijn.Counting
import DeBruijn.Euler

/-!
# The de Bruijn graph (Sections 2 and 3.4 of the paper)

The edges of the de Bruijn graph `G_m` are the words of length `m + 1`, here the functions
`Fin (m + 1) → α`. The edge `w` goes from its prefix `Fin.init w` to its suffix `Fin.tail w`,
and its label is its last symbol `w (Fin.last m)`. No separate type of graphs is needed: the
vertices are the functions `Fin m → α`, and an edge `f` follows an edge `e` exactly if
`Fin.tail e = Fin.init f`.

* `cyc`: a list of length `N` read as a cyclic word; this turns an Euler circuit, which is a
  list of edges, into a closed walk indexed by `ZMod N`.
* `closed_walk_apply`, `isDeBruijn_of_closed_walk`: Lemma 3 (`lem:labels`). On a closed walk
  every edge is spelled by the labels of the walk, and the labels of an Euler circuit of
  `G_m` form a de Bruijn sequence of order `m + 1`.
* `sum_score_closed_walk`: the scores of the edges of a closed walk add up to `m + 1` times
  the sum of the weights of its labels.
* `balanced`, `push`: Lemma 9 (`lem:facts`) for a set of edges that is given by a condition
  on the score.
-/

namespace DeBruijn

open Finset

section cyc

variable {β : Type*} {N : ℕ} [NeZero N]

/-- A list of length `N`, read as a cyclic word. -/
def cyc (l : List β) (h : l.length = N) : ZMod N → β :=
  fun i => l[i.val]'(h ▸ ZMod.val_lt i)

theorem cyc_natCast (l : List β) (h : l.length = N) {j : ℕ} (hj : j < N) :
    cyc l h (j : ZMod N) = l[j]'(h ▸ hj) := by
  simp only [cyc, ZMod.val_natCast_of_lt hj]

/-- A list in which every entry is related to the next one, and the last to the first, gives
a cyclic word in which every entry is related to the next one. -/
theorem cyc_link {R : β → β → Prop} (l : List β) (h : l.length = N) (hchain : l.IsChain R)
    (hclose : ∀ hl : l ≠ [], R (l.getLast hl) (l.head hl)) (i : ZMod N) :
    R (cyc l h i) (cyc l h (i + 1)) := by
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < N ∧ (j : ZMod N) = i :=
    ⟨i.val, ZMod.val_lt i, ZMod.natCast_zmod_val i⟩
  by_cases hlt : j + 1 < N
  · have e : (j : ZMod N) + 1 = ((j + 1 : ℕ) : ZMod N) := by push_cast; rfl
    rw [e, cyc_natCast l h hj, cyc_natCast l h hlt]
    exact List.isChain_iff_getElem.mp hchain j (h ▸ hlt)
  · have hN : j + 1 = N := by omega
    have e : (j : ZMod N) + 1 = ((0 : ℕ) : ZMod N) := by
      rw [Nat.cast_zero, ← Nat.cast_one, ← Nat.cast_add, hN, ZMod.natCast_self]
    have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    rw [e, cyc_natCast l h hj, cyc_natCast l h hpos]
    have hl : l ≠ [] := by
      intro hl; rw [hl] at h; simp at h; omega
    have h2 := hclose hl
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at h2
    have hj' : j = l.length - 1 := by omega
    subst hj'
    exact h2

theorem cyc_injective (l : List β) (h : l.length = N) (hnd : l.Nodup) :
    Function.Injective (cyc l h) := by
  intro i j hij
  exact ZMod.val_injective N ((List.Nodup.getElem_inj_iff hnd).mp hij)

theorem image_cyc [DecidableEq β] (l : List β) (h : l.length = N) :
    univ.image (cyc l h) = l.toFinset := by
  ext w
  simp only [mem_image, mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem _
  · intro hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    exact ⟨(j : ZMod N), cyc_natCast l h (h ▸ hj)⟩

theorem sum_cyc [DecidableEq β] {M : Type*} [AddCommMonoid M] (l : List β) (h : l.length = N)
    (hnd : l.Nodup) (g : β → M) : ∑ i : ZMod N, g (cyc l h i) = ∑ w ∈ l.toFinset, g w := by
  rw [← image_cyc l h, sum_image (fun i _ j _ hij => cyc_injective l h hnd hij)]

/-- A sum over the positions of a cyclic word is a sum over the numbers below its length. -/
theorem sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ZMod N → M) :
    ∑ i : ZMod N, g i = ∑ j ∈ range N, g (j : ZMod N) := by
  refine sum_nbij' (fun i => i.val) (fun j => (j : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro i _; exact mem_range.mpr (ZMod.val_lt i)
  · intro j _; exact mem_univ _
  · intro i _; exact ZMod.natCast_zmod_val i
  · intro j hj; exact ZMod.val_natCast_of_lt (mem_range.mp hj)
  · intro i _; rw [ZMod.natCast_zmod_val]

end cyc

section walk

variable {α : Type*} {m : ℕ} {M : ℕ}

/-- **Lemma 3** (`lem:labels`), first statement. On a closed walk `e` in the de Bruijn graph,
the symbol of the edge `e i` that stands `t` places before its end is the label of the edge
`e (i - t)`. -/
theorem closed_walk_apply (e : ZMod M → (Fin (m + 1) → α))
    (he : ∀ i, Fin.tail (e i) = Fin.init (e (i + 1))) :
    ∀ (t : ℕ) (i : ZMod M) (s : Fin (m + 1)), s.val + t = m →
      e i s = e (i - t) (Fin.last m) := by
  intro t
  induction t with
  | zero =>
    intro i s hs
    have : s = Fin.last m := Fin.ext (by simpa using hs)
    simp [this]
  | succ t ih =>
    intro i s hs
    have hlt : s.val < m := by omega
    have h1 : e i s = Fin.init (e i) ⟨s.val, hlt⟩ := rfl
    have h2 := he (i - 1)
    rw [sub_add_cancel] at h2
    have h3 : Fin.tail (e (i - 1)) ⟨s.val, hlt⟩ = e (i - 1) ⟨s.val + 1, by omega⟩ := rfl
    rw [h1, ← h2, h3, ih (i - 1) ⟨s.val + 1, by omega⟩ (by simp only; omega)]
    congr 1
    push_cast; ring

/-- The edge `e (p + m)` of a closed walk is the window of the labels that begins at `p`. -/
theorem closed_walk_window (e : ZMod M → (Fin (m + 1) → α))
    (he : ∀ i, Fin.tail (e i) = Fin.init (e (i + 1))) (p : ZMod M) (s : Fin (m + 1)) :
    e (p + m) s = e (p + (s : ℕ)) (Fin.last m) := by
  have hs : s.val ≤ m := Nat.lt_succ_iff.mp s.isLt
  rw [closed_walk_apply e he (m - s.val) (p + m) s (by omega)]
  congr 1
  rw [Nat.cast_sub hs]; ring

/-- **Lemma 3** (`lem:labels`), second statement. The labels of a closed walk in `G_m` that
contains every edge exactly once form a de Bruijn sequence of order `m + 1`. -/
theorem isDeBruijn_of_closed_walk (e : ZMod M → (Fin (m + 1) → α))
    (he : ∀ i, Fin.tail (e i) = Fin.init (e (i + 1))) (hbij : Function.Bijective e) :
    CyclicWord.IsDeBruijn (fun i => e i (Fin.last m)) (m + 1) := by
  intro w
  obtain ⟨i, hi⟩ := hbij.2 w
  refine ⟨i - m, ?_, ?_⟩
  · intro t
    show e (i - m + (t : ℕ)) (Fin.last m) = w t
    rw [← closed_walk_window e he (i - m) t, sub_add_cancel, hi]
  · intro p hp
    have h1 : e (p + m) = w := by
      funext s
      rw [closed_walk_window e he p s]; exact hp s
    have h2 := hbij.1 (h1.trans hi.symm)
    rw [← h2, add_sub_cancel_right]

/-- The scores of the edges of a closed walk add up to `m + 1` times the sum of the weights
of its labels, because every label is a symbol of `m + 1` edges. -/
theorem sum_score_closed_walk [DecidableEq α] [NeZero M] (e : ZMod M → (Fin (m + 1) → α))
    (he : ∀ i, Fin.tail (e i) = Fin.init (e (i + 1))) (a c : α) :
    ∑ i, score a c (e i) = ((m + 1 : ℕ) : ℤ) * ∑ i, wt a c (e i (Fin.last m)) := by
  simp only [score]
  rw [sum_comm]
  have h : ∀ s : Fin (m + 1),
      ∑ i : ZMod M, wt a c (e i s) = ∑ i : ZMod M, wt a c (e i (Fin.last m)) := by
    intro s
    have hs : s.val + (m - s.val) = m := by have := s.isLt; omega
    rw [show (fun i => wt a c (e i s)) =
        fun i => wt a c (e (i - ((m - s.val : ℕ) : ZMod M)) (Fin.last m)) from
      funext fun i => by rw [closed_walk_apply e he (m - s.val) i s hs]]
    exact Equiv.sum_comp (Equiv.subRight ((m - s.val : ℕ) : ZMod M))
      (fun i => wt a c (e i (Fin.last m)))
  rw [sum_congr rfl (fun s _ => h s), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end walk

section facts

variable {α : Type*} [DecidableEq α] {m : ℕ}

theorem score_eq_tail (a c : α) (w : Fin (m + 1) → α) :
    score a c w = wt a c (w 0) + score a c (Fin.tail w) := by
  simp [score, Fin.sum_univ_succ, Fin.tail]

theorem score_eq_init (a c : α) (w : Fin (m + 1) → α) :
    score a c w = score a c (Fin.init w) + wt a c (w (Fin.last m)) := by
  simp [score, Fin.sum_univ_castSucc, Fin.init]

/-- **Lemma 9** (`lem:facts`), (i). A set of edges that is given by a condition on the score
has at every vertex `v` as many edges coming in as going out: the edges `bv` and `vb` have
the same score. -/
theorem balanced [Fintype α] (a c : α) (p : ℤ → Prop) [DecidablePred p] (v : Fin m → α) :
    ((univ.filter fun w : Fin (m + 1) → α => p (score a c w)).filter
        fun w => Fin.tail w = v).card =
      ((univ.filter fun w : Fin (m + 1) → α => p (score a c w)).filter
        fun w => Fin.init w = v).card := by
  have h1 : ((univ.filter fun w : Fin (m + 1) → α => p (score a c w)).filter
      fun w => Fin.tail w = v).card = (univ.filter fun b : α => p (wt a c b + score a c v)).card := by
    refine card_nbij' (fun w => w 0) (fun b => Fin.cons b v) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
      rw [← hw.2, ← score_eq_tail]; exact hw.1
    · intro b hb
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hb ⊢
      exact ⟨by rw [score_cons]; exact hb, Fin.tail_cons _ _⟩
    · intro w hw
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hw
      rw [← hw.2]; exact Fin.cons_self_tail w
    · intro b _
      exact Fin.cons_zero _ _
  have h2 : ((univ.filter fun w : Fin (m + 1) → α => p (score a c w)).filter
      fun w => Fin.init w = v).card = (univ.filter fun b : α => p (wt a c b + score a c v)).card := by
    refine card_nbij' (fun w => w (Fin.last m)) (fun b => Fin.snoc v b) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
      rw [← hw.2, add_comm, ← score_eq_init]; exact hw.1
    · intro b hb
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hb ⊢
      exact ⟨by rw [score_snoc, add_comm]; exact hb, Fin.init_snoc _ _⟩
    · intro w hw
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hw
      rw [← hw.2]; exact Fin.snoc_init_self w
    · intro b _
      exact Fin.snoc_last _ _
  rw [h1, h2]

/-- The edge that follows the edge `w` and has the label `b`. -/
def push (b : α) (w : Fin (m + 1) → α) : Fin (m + 1) → α := Fin.snoc (Fin.tail w) b

omit [DecidableEq α] in
theorem init_push (b : α) (w : Fin (m + 1) → α) : Fin.init (push b w) = Fin.tail w :=
  Fin.init_snoc _ _

theorem score_push (a c b : α) (w : Fin (m + 1) → α) :
    score a c (push b w) = score a c w - wt a c (w 0) + wt a c b := by
  rw [push, score_snoc, score_eq_tail a c w]; ring

omit [DecidableEq α] in
theorem push_iterate_apply (b : α) (w : Fin (m + 1) → α) :
    ∀ (j : ℕ) (s : Fin (m + 1)), m + 1 ≤ s.val + j → (push b)^[j] w s = b := by
  intro j
  induction j with
  | zero => intro s hs; have := s.isLt; omega
  | succ j ih =>
    intro s hs
    rw [Function.iterate_succ_apply']
    induction s using Fin.lastCases with
    | last => simp [push]
    | cast s' =>
      simp only [push, Fin.snoc_castSucc]
      exact ih s'.succ (by simp only [Fin.val_castSucc, Fin.val_succ] at hs ⊢; omega)

omit [DecidableEq α] in
/-- **Lemma 9** (`lem:facts`), (ii). After `m + 1` steps with the label `b` every edge has
become the loop `b^(m+1)`. -/
theorem push_iterate (b : α) (w : Fin (m + 1) → α) : (push b)^[m + 1] w = fun _ => b :=
  funext fun s => push_iterate_apply b w (m + 1) s (by omega)

end facts

end DeBruijn
