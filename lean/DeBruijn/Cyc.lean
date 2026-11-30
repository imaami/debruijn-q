module

public import DeBruijn.Basic

/-!
# Lists as cyclic words

`cyc l h` reads a list `l` of length `N` as a cyclic word, that is, as a function on `ZMod N`.
It is used for Euler circuits, which are lists of edges, and for the explicit sequences of
Section 4 of the paper.
-/

@[expose] public section

namespace DeBruijn

open Finset

section cyc

variable {β : Type*} {N : ℕ} [NeZero N]

/-- A list of length `N`, read as a cyclic word. -/
def cyc (l : List β) (h : l.length = N) : ZMod N → β :=
  fun i => l[i.val]'(h ▸ ZMod.val_lt i)

/-- Read a cyclic position from an array whose length is the period. -/
def arrayCyc (a : Array β) (h : a.size = N) (i : ZMod N) : β :=
  a[i.val]'(h ▸ ZMod.val_lt i)

theorem arrayCyc_toArray (l : List β) (h : l.length = N) :
    arrayCyc l.toArray (by simpa using h) = cyc l h := by
  funext i
  exact List.getElem_toArray _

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

end DeBruijn
