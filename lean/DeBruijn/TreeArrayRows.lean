import DeBruijn.TreeDecode

/-!
# Tree arrays as queues of optional edges

Each nonempty queue has one distinguished final entry. Reading it recovers the
parent function and its unique root. The preceding entries are exactly the
free entries of the array.
-/

namespace DeBruijn.Bidkhori

variable {V E : Type*} [DecidableEq V] [Fintype E]

private def freeRow (G : ArcGraph V E) (x : G.FreeEntries G.indegree) (v : V) : List E :=
  List.ofFn fun i => (x v i).val

/-- Append each tree edge or root marker after its row of free entries. -/
def arrayRows (G : ArcGraph V E) (a : G.TreeArray) : Rows V E :=
  fun v => (freeRow G a.2 v).map some ++ [a.1.2.parent v]

variable {G : ArcGraph V E} [Fintype V] [LinearOrder E]

theorem arrayRows_valid (positive : ∀ v, 0 < G.indegree v) (a : G.TreeArray) :
    Residual G a.1.2 Finset.univ (arrayRows G a) := by
  constructor
  · intro v
    change _ = G.indegree v
    have hv := positive v
    simp [arrayRows, freeRow]
    omega
  · intro v f hf
    refine ⟨Finset.mem_univ _, ?_⟩
    simp [arrayRows, freeRow, List.mem_ofFn] at hf
    rcases hf with ⟨i, hi⟩ | hp
    · exact hi ▸ (a.2 v i).property
    · exact a.1.2.source hp.symm
  · intro v
    exact Or.inr ⟨_, rfl⟩

omit [Fintype V] [LinearOrder E] in
theorem arrayRows_injective : Function.Injective (arrayRows G) := by
  rintro ⟨⟨r, T⟩, x⟩ ⟨⟨s, U⟩, y⟩ eq
  have parent : T.parent = U.parent := by
    funext v
    exact Option.some.inj (by simpa only [arrayRows, List.getLast?_concat] using
      (congrArg List.getLast? (congrFun eq v)))
  have hr : r = s := by
    cases U.reaches r with
    | root => rfl
    | step hp _ => rw [← parent, T.atRoot] at hp; cases hp
  subst s
  have hT : T = U := ArcGraph.ParentTree.ext parent
  subst U
  have hxy : x = y := by
    funext v i
    apply Subtype.ext
    have h := congrArg List.dropLast (congrFun eq v)
    simp only [arrayRows, List.dropLast_concat] at h
    have hu := List.map_injective_iff.mpr (Option.some_injective E) h
    exact congrFun (List.ofFn_injective hu) i
  subst y
  rfl

/-- A complete validated family of queues comes from an actual tree array.
The positivity assumption ensures every row still contains its terminal entry. -/
theorem exists_entries_with_rows (positive : ∀ v, 0 < G.indegree v) {r : V}
    (T : G.InTree r) (rows : Rows V E) (h : Residual G T Finset.univ rows) :
    ∃ x : G.FreeEntries G.indegree, arrayRows G (⟨r,T⟩, x) = rows := by
  have length (v : V) : (rows v).length = G.indegree v := h.size v
  have term (v : V) : ∃ l : List E, rows v = l.map some ++ [T.parent v] :=
    (h.last v).resolve_left fun he => by
      have := positive v
      rw [← length, he] at this
      simp at this
  choose data hd using term
  have len (v : V) : (data v).length = G.indegree v - 1 := by
    have hl := length v
    rw [hd] at hl
    simp at hl
    omega
  let entries : G.FreeEntries G.indegree := fun v i =>
    let f := (data v)[i.val]'(by rw [len]; exact i.isLt)
    ⟨f, (h.entry v f (by rw [hd]; simp [f, List.getElem_mem])).2⟩
  refine ⟨entries, ?_⟩
  funext v
  rw [hd]
  suffices hdata : freeRow G entries v = data v by simp [arrayRows, hdata]
  apply List.ext_getElem
  · simp [freeRow, len]
  · intro i hi hj
    simp [freeRow, entries]

theorem exists_array_with_rows (positive : ∀ v, 0 < G.indegree v) {r : V}
    (T : G.InTree r) (rows : Rows V E) (h : Residual G T Finset.univ rows) :
    ∃ a : G.TreeArray, arrayRows G a = rows := by
  obtain ⟨x, eq⟩ := exists_entries_with_rows positive T rows h
  exact ⟨(⟨r, T⟩, x), eq⟩

/-- Extract the nonterminal slot of a row without its edge-availability proof. -/
private def slotValue (rows : Rows V E) (v : V) (i : ℕ) : Option E :=
  ((rows v)[i]?).join

private theorem slot_array (a : G.TreeArray) (v : V) (i : Fin (G.indegree v - 1)) :
    slotValue (arrayRows G a) v i = some (a.2 v i).val := by
  have hi : i.val < ((freeRow G a.2 v).map some).length := by
    simpa [freeRow] using i.isLt
  unfold slotValue arrayRows
  rw [List.getElem?_append_left hi]
  simp [freeRow]

/-- Recover actual entries by indexing each queue. The erased certificate
guarantees every nonterminal slot contains an outgoing edge. -/
def readRows (r : V) (rows : Rows V E)
    (valid : ∃ (T : G.InTree r) (x : G.FreeEntries G.indegree), arrayRows G (⟨r,T⟩,x) = rows) :
    G.TreeArray := by
  let p v := ((rows v).getLast?).join
  have parent_eq {T : G.InTree r} {x : G.FreeEntries G.indegree}
      (eq : arrayRows G (⟨r,T⟩,x) = rows) : p = T.parent := by
    funext v
    simp [p, ← eq, arrayRows, List.getLast?_concat]
  let tree : G.InTree r :=
    { parent := p
      atRoot := by obtain ⟨T, x, eq⟩ := valid; rw [parent_eq eq]; exact T.atRoot
      source := by obtain ⟨T, x, eq⟩ := valid; rw [parent_eq eq]; exact fun hp => T.source hp
      reaches := by obtain ⟨T, x, eq⟩ := valid; rw [parent_eq eq]; exact T.reaches }
  have slot (v : V) (i : Fin (G.indegree v - 1)) :
      ∃ e, slotValue rows v i = some e ∧ G.src e = v := by
    obtain ⟨T, x, eq⟩ := valid
    rw [← eq]
    exact ⟨_, slot_array _ _ _, (x v i).2⟩
  let xs : G.FreeEntries G.indegree := fun v i =>
    let z := slotValue rows v i
    have hz : z.isSome := by obtain ⟨e, he, _⟩ := slot v i; simp [z, he]
    ⟨z.get hz, by obtain ⟨e, he, hs⟩ := slot v i; simpa [z, he] using hs⟩
  exact (⟨r, tree⟩, xs)

theorem readRows_correct (r : V) (rows : Rows V E) (valid) :
    arrayRows G (readRows r rows valid) = rows := by
  obtain ⟨T, x, eq⟩ := valid
  subst rows
  congr 1
  apply Prod.ext
  · apply congrArg (Sigma.mk r)
    apply ArcGraph.ParentTree.ext
    funext v
    simp [readRows, arrayRows, List.getLast?_concat]
  · funext v i
    apply Subtype.ext
    unfold readRows
    dsimp only
    simp [slot_array]

end DeBruijn.Bidkhori
