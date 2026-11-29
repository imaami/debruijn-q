module

public import DeBruijn.TreeDecode
public import Mathlib.Algebra.BigOperators.Fin

/-! # Indexed occurrence counters for the tree-array elimination

A zero counter identifies a live edge with no copies in any row. When removing a row
entry, decrement only its counter; mark the consumed edge by setting its counter to one.
Initializing the table visits each row entry once.
-/

@[expose] public section

namespace DeBruijn.Bidkhori.Fast

variable {V E : Type*} {M N : ℕ} [Fintype V] [DecidableEq V] [LinearOrder E]

/-- Total remaining occurrences of an edge in all the unread suffixes. -/
def copies (rows : Rows V E) (e : E) : ℕ := ∑ v, (rows v).count (some e)

/-- A consumed edge carries one extra unit so it cannot be selected again. -/
def Rep (code : E ≃o Fin M) (S : Finset E) (rows : Rows V E) (a : Vector ℕ M) : Prop :=
  ∀ e, a[(code e).val] = copies rows e + if e ∈ S then 0 else 1

omit [DecidableEq V] in
theorem rep_zero {code : E ≃o Fin M} {S : Finset E} {rows : Rows V E} {a : Vector ℕ M}
    (h : Rep code S rows a) (e : E) : a[(code e).val] = 0 ↔ e ∈ eligible S rows := by
  rw [h e]
  by_cases he : e ∈ S
  · simp [eligible, he, copies, Finset.sum_eq_zero_iff, List.count_eq_zero]
  · simp [he, eligible]

/-- One indexed mark and, apart from the terminal entry, one decrement. -/
def update (a : Vector ℕ M) (f : Fin M) (g : Option (Fin M)) : Vector ℕ M :=
  let marked := a.set f.val 1
  match g with
  | none => marked
  | some x => marked.set x.val (marked[x.val]-1)

private theorem copies_pop {rows : Rows V E} {v : V} {g : Option E} {rest : List (Option E)}
    (hh : rows v = g :: rest) (e : E) :
    copies rows e = copies (removeHead v rows) e + if g = some e then 1 else 0 := by
  unfold copies
  calc
    _ = ∑ u, (((removeHead v rows) u).count (some e) +
        if u = v then (if g = some e then 1 else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases huv : u = v
      · subst u
        by_cases hg : g = some e
        · simp [hh, removeHead, hg]
        · simp [hh, removeHead, List.count_cons_of_ne hg, hg]
      · simp [removeHead, huv]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem update_rep {code : E ≃o Fin M} {S : Finset E} {rows : Rows V E} {a : Vector ℕ M}
    {f : E} {v : V} {g : Option E} {rest : List (Option E)}
    (h : Rep code S rows a) (hf : f ∈ eligible S rows) (hh : rows v = g :: rest) :
    Rep code (S.erase f) (removeHead v rows) (update a (code f) (g.map code)) := by
  intro e
  have ⟨hmem, hnoc⟩ := Finset.mem_filter.mp hf
  have hzero := (rep_zero h f).mpr hf
  have hcf := h f
  have he := h e
  have hp := copies_pop hh e
  have eqv (x y : E) : (code x).val = (code y).val ↔ x = y :=
    ⟨fun h => code.injective (Fin.ext h), congrArg (fun z => (code z).val)⟩
  have hgf : g ≠ some f := by
    intro hg
    exact hnoc v (by simp [hh, hg])
  cases g with
  | none =>
    by_cases hef : e = f
    · subst e; simp [update, hmem] at *; omega
    · simp [update, eqv, hef, Ne.symm hef] at *
      omega
  | some g =>
    have hgf' : g ≠ f := by simpa using hgf
    by_cases hef : e = f
    · subst e; simp [update, Vector.getElem_set, eqv, hgf', hmem] at *; omega
    · by_cases hge : g = e
      · subst g
        simp [update, eqv, hef, Ne.symm hef] at *
        omega
      · simp [update, Vector.getElem_set, eqv, hge, hef, Ne.symm hef] at *
        omega

/-- Fold one row into the histogram, one counter increment per nonterminal entry. -/
def addRow (code : E ≃o Fin M) (a : Vector ℕ M) : List (Option E) → Vector ℕ M
  | [] => a
  | none :: xs => addRow code a xs
  | some x :: xs => addRow code (a.set (code x).val (a[(code x).val] + 1)) xs

private theorem addRow_get (code : E ≃o Fin M) (a : Vector ℕ M) (xs : List (Option E)) (e : E) :
    (addRow code a xs)[(code e).val] = a[(code e).val] + xs.count (some e) := by
  induction xs generalizing a with
  | nil => simp [addRow]
  | cons x xs ih =>
    cases x with
    | none => simp [addRow, ih]
    | some x =>
      by_cases hx : x = e
      · subst x; simp [addRow, ih]; omega
      · have hne : (code x).val ≠ (code e).val := fun h => hx (code.injective (Fin.ext h))
        simp [addRow, ih, hne, hx]

/-- Enumeration of the rows supplies each vertex once. Its order does not matter here. -/
def initCounters (code : E ≃o Fin M) (vc : V ≃ Fin N) (rows : Rows V E) : Vector ℕ M :=
  (List.ofFn fun i => rows (vc.symm i)).foldl (addRow code) (Vector.replicate M 0)

private theorem fold_get (code : E ≃o Fin M) (a : Vector ℕ M) (ls : List (List (Option E)))
    (e : E) : (ls.foldl (addRow code) a)[(code e).val] =
      a[(code e).val] + (ls.map fun l => l.count (some e)).sum := by
  induction ls generalizing a with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, addRow_get, Nat.add_assoc]

omit [DecidableEq V] in
theorem initialize_rep [Fintype E] (code : E ≃o Fin M) (vc : V ≃ Fin N) (rows : Rows V E) :
    Rep code Finset.univ rows (initCounters code vc rows) := by
  intro e
  simp [initCounters, fold_get, List.map_ofFn, List.sum_ofFn, copies]
  exact vc.symm.sum_comp (fun v => (rows v).count (some e))

/-- Number of cells in the unread row suffixes. -/
def rowEntries (rows : Rows V E) : ℕ := ∑ v, (rows v).length

omit [LinearOrder E] in
theorem residual_entries {G : ArcGraph V E} {r : V} {T : G.InTree r} {S rows}
    (hr : Residual G T S rows) : rowEntries rows = S.card := by
  simp only [rowEntries, hr.size]
  exact (Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ) (f := G.dst)
    (fun e _ => Finset.mem_univ _)).symm

/-- Exact number of row-entry visits by the initializer's nested fold. Each such visit
inspects one option, and the nonterminal case reads and writes one indexed counter. -/
theorem initialize_visits [Fintype E] (code : E ≃o Fin M) (vc : V ≃ Fin N)
    {G : ArcGraph V E} {r : V} {T : G.InTree r} {rows}
    (hr : Residual G T Finset.univ rows) :
    ((List.ofFn fun i => rows (vc.symm i)).map List.length).sum = M := by
  rw [List.map_ofFn, List.sum_ofFn]
  calc
    _ = rowEntries rows := vc.symm.sum_comp (fun v => (rows v).length)
    _ = _ := residual_entries hr
    _ = M := by simp [Fintype.card_congr code.toEquiv]

/-- The occurrence counter for a live edge is at most the number of unread cells.
A consumed edge has no remaining copies and stores just the mark. -/
theorem counter_le [Fintype E] {code : E ≃o Fin M} {G : ArcGraph V E} {r : V}
    {T : G.InTree r} {S rows a} (hr : Residual G T S rows) (ha : Rep code S rows a)
    (e : E) : a[(code e).val] ≤ M := by
  rw [ha e]
  by_cases he : e ∈ S
  · simp only [he, ite_eq_left, Nat.add_zero]
    calc
      copies rows e ≤ rowEntries rows :=
        Finset.sum_le_sum fun v _ => List.count_le_length
      _ = _ := residual_entries hr
      _ ≤ Fintype.card E := Finset.card_le_univ _
      _ = M := (Fintype.card_congr code.toEquiv).trans (Fintype.card_fin M)
  · have hz : copies rows e = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      exact List.count_eq_zero_of_not_mem (fun h => he (hr.entry v e h).1)
    have := (code e).isLt
    simp [he, hz]; omega

end DeBruijn.Bidkhori.Fast
