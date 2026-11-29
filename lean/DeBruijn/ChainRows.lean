module

public import DeBruijn.Chain

/-! # From indexed rows to the paper's list of Hamiltonian paths -/

@[expose] public section

namespace DeBruijn

private theorem lastRow {k : ℕ} (hk : 0 < k) {β : Type*} (f : Fin k → β) :
    (List.ofFn f).getLast? = some (f ⟨k-1, by omega⟩) := by
  rw [List.getLast?_eq_getElem?, List.length_ofFn, List.getElem?_eq_getElem
    (show k-1 < (List.ofFn f).length by rw [List.length_ofFn]; omega), List.getElem_ofFn]

private theorem firstRow {k : ℕ} (hk : 0 < k) {β : Type*} (f : Fin k → β) :
    (List.ofFn f).head? = some (f ⟨0, hk⟩) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem
    (show 0 < (List.ofFn f).length by simpa using hk), List.getElem_ofFn]

/-- The indexed block construction has the same list-of-paths interpretation
as the printed chains. This is the converse representation change to
`IsPathChain.isBlockChain`. -/
theorem IsBlockChain.exists_pathChain {k : ℕ} {P : ℕ → ℕ → Fin k}
    (hc : IsBlockChain k P) (hk : 0 < k) : ∃ ps : List (List (Fin k)), IsPathChain ps := by
  let row := fun q : ℕ => List.ofFn fun r : Fin k => P q r
  let ps := List.ofFn fun q : Fin k => row q
  refine ⟨ps, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ps]
  · intro p hp
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨List.nodup_ofFn.mpr (fun i j h => Fin.ext (hc.inj q q.isLt _ i.isLt _ j.isLt h)), ?_⟩
    simp [row]
  · apply List.isChain_iff_getElem.mpr
    intro q hq
    have hq' : q+1 < k := by simpa [ps] using hq
    simp only [ps, row, List.getElem_ofFn, lastRow hk, firstRow hk, Option.some.injEq]
    simpa [Nat.mod_eq_of_lt hq'] using (hc.link q (by omega)).symm
  · intro p hp q hq
    simp only [ps, lastRow hk, firstRow hk, Option.mem_some_iff] at hp hq
    subst p; subst q
    simp only [row, lastRow hk, firstRow hk, Option.some.injEq]
    have hh : k-1+1 = k := by omega
    simpa [hh] using (hc.link (k-1) (by omega)).symm
  · rw [List.nodup_flatMap]
    constructor
    · intro p hp
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hp
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij h
      rw [getElem_arcs, getElem_arcs] at h
      simp only [row, List.getElem_ofFn] at h
      simp only [length_arcs, row, List.length_ofFn] at hi hj
      have eq := hc.inj q q.isLt i (by omega) j (by omega) (Prod.mk.inj h).1
      omega
    · apply List.pairwise_ofFn.mpr
      intro a b hab
      apply List.disjoint_left.mpr
      rintro ⟨x,y⟩ ha hb
      obtain ⟨i, hi, hx, hy⟩ := mem_arcs_iff.mp ha
      obtain ⟨j, hj, hx', hy'⟩ := mem_arcs_iff.mp hb
      simp only [row, List.length_ofFn] at hi hj
      simp only [row, List.getElem_ofFn] at hx hy hx' hy'
      have eq := (hc.arcs a a.isLt b b.isLt i j hi hj (hx.trans hx'.symm) (hy.trans hy'.symm)).1
      exact (Fin.ne_of_lt hab) (Fin.ext eq)

end DeBruijn
