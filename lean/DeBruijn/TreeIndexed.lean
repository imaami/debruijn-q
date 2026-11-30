module

public import DeBruijn.TreeFastEquiv
public import DeBruijn.TreeNumbering

/-! # Running the tree-array map directly on numeric addresses

The elimination loop can operate entirely on numbered edges and vertices.
It only needs the destination address of each edge. The numbering of edges
preserves order, so the least eligible edge is preserved at every step.
-/

@[expose] public section

namespace DeBruijn.Bidkhori.Fast

variable {V E : Type*} [Fintype V] [DecidableEq V] [LinearOrder E] {M N : ℕ}

/-- Encode the input lists by their vertex and edge addresses. -/
def numberedRows (ec : E ≃o Fin M) (vc : V ≃ Fin N) (rows : Rows V E) : Rows (Fin N) (Fin M) :=
  fun i => (rows (vc.symm i)).map (Option.map ec)

def numberedPair (ec : E ≃o Fin M) (p : E × Option E) :=
  (ec p.1,p.2.map ec)

/-- Source addresses are immaterial to running the forward elimination; each
chosen edge pops the queue indexed by the destination address. -/
def dstGraph (dst : Fin M → Fin N) : ArcGraph (Fin N) (Fin M) := ⟨dst,dst⟩

omit [Fintype V] [DecidableEq V] in
private theorem map_walkAux (G : ArcGraph V E) (ec : E ≃o Fin M) (vc : V ≃ Fin N)
    (dst : Fin M → Fin N) (hd : ∀ f, dst (ec f) = vc (G.dst f))
    (fuel : ℕ) (tab : Vector (List (Option E)) N) (a : Vector ℕ M) (s : TreeArray.Cursor)
    (revLog : List (E × Option E)) (probes : ℕ) :
    walkAux (dstGraph dst) (OrderIso.refl _) (Equiv.refl _) fuel
      (tab.map (List.map (Option.map ec))) a s (revLog.map (numberedPair ec)) probes =
      (walkAux G ec vc fuel tab a s revLog probes).map
        (fun out => (out.1.map (numberedPair ec),out.2)) := by
  induction fuel generalizing tab a s revLog probes with
  | zero => simp [walkAux]
  | succ n ih =>
    simp only [walkAux]
    let sel := TreeArray.select M (ready a) s
    by_cases h : sel.edge < M
    · let f : Fin M := ⟨sel.edge,h⟩
      have he : dst f = vc (G.dst (ec.symm f)) := by simpa using hd (ec.symm f)
      simp only [dite_eq_left (show (TreeArray.select M (ready a) s).edge < M from h)]
      have idF : (OrderIso.refl (Fin M)).symm ⟨(TreeArray.select M (ready a) s).edge,h⟩ = f := rfl
      simp only [dstGraph, Equiv.refl_apply, OrderIso.refl_apply, Vector.getElem_map, idF, he]
      cases ht : tab[(vc (G.dst (ec.symm f))).val] with
      | nil => rfl
      | cons g tail =>
        simp only [List.map_cons, ec.apply_symm_apply]
        have idOpt (o : Option (Fin M)) : o.map (OrderIso.refl (Fin M)) = o := by cases o <;> rfl
        simp only [idOpt]
        rw [← Vector.map_set]
        simpa [numberedPair,dstGraph,f,sel] using ih (tab.set (vc (G.dst (ec.symm f))).val tail) _ _
          ((ec.symm f, g) :: revLog) (probes + sel.probes)
    · simp [show ¬(TreeArray.select M (ready a) s).edge < M from h]

private theorem number_count (ec : E ≃o Fin M) (l : List (Option E)) (e : E) :
    (l.map (Option.map ec)).count (some (ec e)) = l.count (some e) := by
  induction l with
  | nil => rfl
  | cons g tail ih =>
    cases g with
    | none => simpa using ih
    | some x =>
      by_cases h : x = e
      · subst x; simp [ih]
      · have hne : ec x ≠ ec e := fun eq => h (ec.injective eq)
        simp [List.count_cons,ih,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr hne]

omit [DecidableEq V] in
private theorem numbered_init [Fintype E] (ec : E ≃o Fin M) (vc : V ≃ Fin N) (rows : Rows V E) :
    initCounters (OrderIso.refl _) (Equiv.refl _) (numberedRows ec vc rows) =
      initCounters ec vc rows := by
  apply Vector.ext
  intro i hi
  let e := ec.symm ⟨i,hi⟩
  have he : ec e = ⟨i,hi⟩ := ec.apply_symm_apply _
  have a := initialize_rep ec vc rows e
  simp [he] at a
  have b := initialize_rep (OrderIso.refl _) (Equiv.refl _) (numberedRows ec vc rows) (ec e)
  have h : copies (numberedRows ec vc rows) (ec e) = copies rows e := by
    simp only [copies,numberedRows,number_count]
    exact vc.symm.sum_comp (fun v => (rows v).count (some e))
  rw [h] at b
  simp [he] at b
  exact b.trans a.symm

omit [DecidableEq V] in
/-- Numeric and abstract representations take exactly the same branches and perform
the same number of scan probes, on every input (including malformed rows). -/
theorem numbered_run [Fintype E] (G : ArcGraph V E) (ec : E ≃o Fin M) (vc : V ≃ Fin N)
    (dst : Fin M → Fin N) (hd : ∀ f, dst (ec f) = vc (G.dst f)) (rows : Rows V E) :
    run (dstGraph dst) (OrderIso.refl _) (Equiv.refl _) (numberedRows ec vc rows) =
      (run G ec vc rows).map (fun out => (out.1.map (numberedPair ec),out.2)) := by
  unfold run
  rw [numbered_init]
  have tab : (Vector.ofFn fun v : Fin N => numberedRows ec vc rows ((Equiv.refl _).symm v)) =
      (Vector.ofFn fun v : Fin N => rows (vc.symm v)).map (List.map (Option.map ec)) := by
    apply Vector.ext
    simp [numberedRows]
  rw [tab]
  exact map_walkAux G ec vc dst hd _ _ _ _ [] 0

/-- Run the numbered machine. No words are re-encoded or unraveled in its loop. -/
def indexedRun (dst : Fin M → Fin N) (rows : Rows (Fin N) (Fin M)) :=
  runTree (dstGraph dst) (OrderIso.refl _) (Equiv.refl _) rows

private theorem numbered_lookup (ec : E ≃o Fin M) (log : List (E × Option E)) (e : E) :
    logParent (log.map (numberedPair ec)) (ec e) = (logParent log e).map ec := by
  induction log with
  | nil => simp [logParent]
  | cons p tail ih =>
    obtain ⟨x,g⟩ := p
    by_cases he : e = x
    · subst x; simp [numberedPair,logParent]
    · have hn : ec e ≠ ec x := fun h => he (ec.injective h)
      simpa [numberedPair,logParent,List.lookup_cons,beq_eq_false_iff_ne.mpr he,
        beq_eq_false_iff_ne.mpr hn] using ih

omit [DecidableEq V] in
/-- Reading the numeric tree preserves the root, every parent and the measured probe count. -/
theorem indexedRun_eq [Fintype E] (G : ArcGraph V E) (ec : E ≃o Fin M) (vc : V ≃ Fin N)
    (dst : Fin M → Fin N) (hd : ∀ f, dst (ec f) = vc (G.dst f)) (rows : Rows V E) :
    indexedRun dst (numberedRows ec vc rows) = (runTree G ec vc rows).map
      (fun ((root,p),reads) => ((ec root,fun f => (p (ec.symm f)).map ec),reads)) := by
  unfold indexedRun runTree
  rw [numbered_run G ec vc dst hd]
  cases h : run G ec vc rows with
  | none => rfl
  | some pair =>
    obtain ⟨log,n⟩ := pair
    cases z : log.getLast? with
    | none => simp [z]
    | some p =>
      simp [z, numberedPair, parents_get]
      funext i
      obtain ⟨e,rfl⟩ := ec.surjective i
      calc
        _ = logParent (log.map (numberedPair ec)) (ec e) := parents_get (OrderIso.refl _) _ (ec e)
        _ = _ := by rw [numbered_lookup,ec.symm_apply_apply]

/-- Run the fully numeric machine on an encoded tree array. Its root and
parent table are the numeric addresses of those of the bijection. -/
theorem indexed_realizes [Fintype E] (G : ArcGraph V E) (positive : ∀ v, 0 < G.indegree v)
    (a : G.TreeArray) (ec : E ≃o Fin M) (vc : V ≃ Fin N) (dst : Fin M → Fin N)
    (hd : ∀ f, dst (ec f) = vc (G.dst f)) :
    let t := treeArrayEquiv G positive a
    ∃ reads ≤ M, indexedRun dst (numberedRows ec vc (arrayRows G a)) =
      some ((ec t.1, fun i => (t.2.parent (ec.symm i)).map ec),reads) := by
  dsimp only
  obtain ⟨n,hn,he⟩ := realizes_bijection G positive a ec vc
  exact ⟨n,hn,by rw [indexedRun_eq G ec vc dst hd,he]; rfl⟩

end DeBruijn.Bidkhori.Fast


namespace DeBruijn.TreeCoding

/-- Destination in the redirected stage. Cache the number of original vertices
`base` once per stage; each call then needs one comparison and at most one remainder. -/
def numberedDst {M : ℕ} (base : ℕ) (hb : 0 < base) (r f : Fin M) : Fin (base + 1) :=
  ⟨if f = r then base else f.val % base, by split <;> first | omega | exact Nat.lt_succ_of_lt (Nat.mod_lt _ hb)⟩

theorem numberedDst_spec {k j : ℕ} (hk : 0 < k) (r w : Fin (j+1) → Fin k) :
    numberedDst (k^j) (pow_pos hk _) (wordNumber r) (wordNumber w) =
      redirectNumber (((deBruijnGraph (Fin k) j).redirect r).dst w) := by
  apply Fin.ext
  exact (numbered_redirect hk r w).2.symm

end DeBruijn.TreeCoding
