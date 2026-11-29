module

public import DeBruijn.TreeCoding
public import DeBruijn.TreeNumbering

/-!
# The free symbols for one fixed-root tree lift

Number the vertices by their base-`k` words. Each vertex has `k-1` free
slots, except the suffix of the prescribed edge, which has `k-2`. Flattening
these rows and appending each slot's letter to its source vertex identifies
the free lists with a single input word.
-/

@[expose] public section

namespace DeBruijn.TreeCoding

variable {k j : ℕ}

/-- Prepending one arbitrary letter enumerates the incoming edges. -/
theorem stage_indegree (v : Fin j → Fin k) :
    (deBruijnGraph (Fin k) j).indegree v = k := by
  unfold ArcGraph.indegree
  change (Finset.univ.filter (fun w : Fin (j + 1) → Fin k => (deBruijnGraph (Fin k) j).dst w = v)).card = k
  rw [← Fintype.card_subtype]
  trans Fintype.card (Fin k)
  · exact Fintype.card_congr (stageIncomingEquiv v).symm
  · exact Fintype.card_fin k

theorem sum_rowSize (hk : 2 ≤ k) (t : Fin (k ^ j)) :
    ∑ i, rowSize k t i = extra k j := by
  have h : ∀ i, rowSize k t i + (if i = t then 1 else 0) = k - 1 := by
    intro i
    unfold rowSize
    split <;> omega
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  rw [Finset.sum_add_distrib] at sum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at sum
  unfold extra
  rw [Nat.mul_comm]
  omega

/-- Encode precisely the available free slots using letters of the alphabet.
The inverse recovers the input word by reading the last letters of the edges. -/
def stageEntriesEquiv (hk : 2 ≤ k) (r : Fin (j + 1) → Fin k) :
    (Fin (extra k j) → Fin k) ≃ (deBruijnGraph (Fin k) j).FreeEntries (fun v =>
      (deBruijnGraph (Fin k) j).indegree v - if v = (deBruijnGraph (Fin k) j).dst r
        then 1 else 0) := by
  let code : (Fin j → Fin k) ≃ Fin (k ^ j) := wordNumber
  let t := code (Fin.tail r)
  let slot : (Σ i, Fin (rowSize k t i)) ≃ Fin (extra k j) :=
    finSigmaFinEquiv.trans (finCongr (sum_rowSize hk t))
  refine ((slot.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCurry (fun _ _ => Fin k))).trans ?_
  refine (code.piCongr (fun v => (Equiv.arrowCongr (finCongr ?_) (stageOutgoingEquiv v).symm))).symm
  change (deBruijnGraph (Fin k) j).indegree v - (if v = Fin.tail r then 1 else 0) - 1 =
    rowSize k t (code v)
  simp [rowSize, t, stage_indegree]

/-- The actual free entry read by the fixed-root code is the letter at the
closed packed address. The full outgoing edge appends that letter to the
numbered row vertex. -/
theorem stageEntries_numbered_slot (hk : 2 ≤ k) (r : Fin (j + 1) → Fin k)
    (word : Fin (extra k j) → Fin k) (v : Fin j → Fin k)
    (s : Fin ((deBruijnGraph (Fin k) j).indegree v -
      (if v = (deBruijnGraph (Fin k) j).dst r then 1 else 0) - 1)) :
    ∃ i : Fin (extra k j),
      i.val = rowOffset k (wordNumber (Fin.tail r)).val (wordNumber v).val + s.val ∧
      (stageEntriesEquiv hk r word v s).val = Fin.snoc v (word i) := by
  let t := wordNumber (Fin.tail r)
  let q := wordNumber v
  let localSlot : Fin (rowSize k t q) := Fin.cast (by
    rw [stage_indegree]
    simp [t, q, rowSize, deBruijnGraph]; congr 2) s
  let i := Fin.cast (sum_rowSize hk t) (finSigmaFinEquiv ⟨q, localSlot⟩)
  refine ⟨i, numbered_slot hk t q localSlot, ?_⟩
  rfl

/-- Every generic Bidkhori–Kishore bijection on the redirected graphs induces a
single fixed-root code for every dimension. All slot counts, tree identifications
and inverse compositions are included here. -/
def codeOfTreeArrayEquiv (hk : 2 ≤ k)
    (bk : ∀ j (r : Fin (j + 1) → Fin k),
      let H := (deBruijnGraph (Fin k) j).redirect r
      H.TreeArray ≃ (Σ f, H.LineTree f))
    (m : ℕ) (r : Fin m → Fin k) :
    (Fin (budget k m) → Fin k) ≃ (deBruijnGraph (Fin k) m).InTree r :=
  codeOfLineEquiv hk (fun j root =>
    ((Equiv.refl _).prodCongr (stageEntriesEquiv hk root)).trans
      (ArcGraph.fixedRootFromLineBijection _ root (bk j root))) m r

end DeBruijn.TreeCoding
