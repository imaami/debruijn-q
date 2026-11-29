module

public import DeBruijn.TowerCost
public import DeBruijn.TreeDigitTable

/-! # Building the stage queues directly from numbered input and parent digits -/

@[expose] public section

namespace DeBruijn.TreeCoding.Tower

open Bidkhori

variable {k j : ℕ}

def appendNumber (v : Fin (k^j)) (d : Fin k) : Fin (k^(j+1)) :=
  ⟨v.val*k + d.val, by
    have h := Nat.mul_le_mul_right k (Nat.succ_le_of_lt v.isLt)
    rw [Nat.succ_mul] at h
    rw [pow_succ]; have hd := d.isLt; omega⟩

private theorem appendNumber_word (v : Fin j → Fin k) (d : Fin k) :
    appendNumber (wordNumber v) d = wordNumber (Fin.snoc v d) :=
  Fin.ext (numbered_append v d).symm

def slotAddress (hk : 2 ≤ k) (t v : Fin (k^j)) (s : Fin (rowSize k t v)) :
    Fin (extra k j) :=
  ⟨rowOffset k t.val v.val + s.val, by
    rw [← numbered_slot hk t v s, ← sum_rowSize hk t]
    exact (finSigmaFinEquiv (n := rowSize k t) ⟨v,s⟩).isLt⟩

/-- Assemble the outgoing edge numbers of one queue. The final queue is the
sink marker; the other rows end with the redirected edge or with a table lookup. -/
def numericRows (hk : 2 ≤ k) (root : Fin (k^(j+1))) (prev : DigitTable k j)
    (word : Fin (extra k j) → Fin k) : Fin (k^j+1) → List (Option (Fin (k^(j+1)))) :=
  let vertices := k^j
  let source := root.val / k
  let target : Fin (k^j) := ⟨root.val % vertices, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
  fun row =>
    if h : row.val < vertices then
      let v : Fin (k^j) := ⟨row.val,h⟩
      let values := List.ofFn fun s : Fin (rowSize k target v) =>
        some (appendNumber v (word (slotAddress hk target v s)))
      values ++ [if row.val = source then some root else (prev[row.val]).map (appendNumber v)]
    else [none]

private theorem row_at {r : Fin (j+1) → Fin k} (T : (deBruijnGraph (Fin k) j).InTree (Fin.init r))
    (v : Fin j → Fin k) :
    ((digitsOfTree T)[(wordNumber v).val]).map (appendNumber (wordNumber v)) =
      (T.parent v).map wordNumber := by
  simp only [digitsOfTree, Vector.getElem_ofFn]
  change (((T.parent (wordNumber.symm (wordNumber v))).map _).map _) = _
  rw [wordNumber.symm_apply_apply]
  cases hp : T.parent v with
  | none => rfl
  | some f =>
    have src : Fin.init f = v := T.source hp
    subst v
    simp [appendNumber_word, Fin.snoc_init_self]

private theorem mapped_abstract (hk : 2 ≤ k) (r : Fin (j+1) → Fin k)
    (T : (deBruijnGraph (Fin k) j).InTree (Fin.init r))
    (w : Fin (extra k j) → Fin k) (v : Fin j → Fin k) :
    ((arrayRows _ (inputArray hk r T w) (some v)).map (Option.map wordNumber)) =
      (List.ofFn (fun i : Fin (((deBruijnGraph (Fin k) j).redirect r).indegree (some v) - 1) =>
        some (wordNumber ((inputArray hk r T w).2 (some v) i).val))) ++
      [(if v = Fin.init r then some r else T.parent v).map wordNumber] := by
  change (((List.ofFn _).map some ++ [_]).map (Option.map wordNumber)) = _
  simp only [List.map_append, List.map_ofFn, List.map_cons, List.map_nil]
  rfl

theorem numericRows_eq (hk : 2 ≤ k) (r : Fin (j+1) → Fin k)
    (T : (deBruijnGraph (Fin k) j).InTree (Fin.init r))
    (w : Fin (extra k j) → Fin k) :
    numericRows hk (wordNumber r) (digitsOfTree T) w = fun i =>
      (arrayRows _ (inputArray hk r T w) (redirectNumber.symm i)).map (Option.map wordNumber) := by
  funext i
  obtain ⟨u,rfl⟩ := redirectNumber.surjective i
  rw [redirectNumber.symm_apply_apply]
  cases u with
  | none =>
    have h : ((deBruijnGraph (Fin k) j).redirect r).indegree none - 1 = 0 := by
      simp [ArcGraph.indegree_redirect_sink]
    unfold numericRows
    rw [dite_eq_right (by simp)]
    change [none] = (((List.ofFn (n := ((deBruijnGraph (Fin k) j).redirect r).indegree none - 1)
      _).map some ++ [none]).map (Option.map wordNumber))
    have empty : ∀ f : Fin (((deBruijnGraph (Fin k) j).redirect r).indegree none - 1) →
        (Fin (j+1) → Fin k), List.ofFn f = [] := fun _ => List.eq_nil_of_length_eq_zero (by simp [h])
    simp [empty]
  | some v =>
    have ⟨hsrc,hdst⟩ := numbered_endpoints (by omega : 0 < k) r
    change (wordNumber (Fin.init r)).val = _ at hsrc
    change (wordNumber (Fin.tail r)).val = _ at hdst
    have width : ((deBruijnGraph (Fin k) j).redirect r).indegree (some v) - 1 =
        rowSize k (wordNumber (Fin.tail r)) (wordNumber v) := by
      rw [ArcGraph.indegree_redirect_old, stage_indegree]
      simp [rowSize, deBruijnGraph]; congr 2
    rw [mapped_abstract]
    unfold numericRows
    rw [dite_eq_left (by simp)]
    simp only [redirectNumber_some, ← hdst, ← hsrc]
    apply congrArg₂ List.append
    · apply List.ext_getElem
      · simp [width]
      · intro n hn hm
        have hs : n < ((deBruijnGraph (Fin k) j).redirect r).indegree (some v) - 1 := by
          simpa using hm
        let slot := Fin.cast (congrArg (· - 1) (ArcGraph.indegree_redirect_old _ r v)) ⟨n,hs⟩
        obtain ⟨idx, hi, he⟩ := stageEntries_numbered_slot hk r w v slot
        simp only [List.getElem_ofFn]
        calc
          _ = some (appendNumber (wordNumber v) (w idx)) := by
            apply congrArg some
            apply congrArg (appendNumber (wordNumber v))
            apply congrArg w
            apply Fin.ext
            simpa only [slotAddress, slot, Fin.val_cast, redirectNumber_some, ← hdst] using hi.symm
          _ = _ := by
            change some (appendNumber (wordNumber v) (w idx)) =
              some (wordNumber (stageEntriesEquiv hk r w v slot).val)
            rw [he, appendNumber_word]
    · by_cases hv : v = Fin.init r
      · subst v; simp
      · have diff : (wordNumber v).val ≠ (wordNumber (Fin.init r)).val :=
          fun eq => hv (wordNumber.injective (Fin.ext eq))
        simp [diff,hv,row_at]

end DeBruijn.TreeCoding.Tower
