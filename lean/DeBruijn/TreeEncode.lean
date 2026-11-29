module

public import DeBruijn.Basic
public import DeBruijn.TreeDecode

/-!
# Recovering the tree array by peeling a line-graph tree

The least remaining edge with no remaining child is determined entirely by
the parent function of the line-graph tree. Each edge writes its parent to
the row at its destination. This is the inverse order in Section 5.
-/

@[expose] public section

namespace DeBruijn.Bidkhori

open ArcGraph

variable {V E : Type*} {G : ArcGraph V E} {r : E}

private inductive AtDepth (p : E → Option E) (r : E) : E → ℕ → Prop
  | root : AtDepth p r r 0
  | step {v w n} : p v = some w → AtDepth p r w n → AtDepth p r v (n + 1)

private theorem depth_exists (T : G.LineTree r) (v : E) : ∃ n, AtDepth T.parent r v n := by
  induction T.reaches v with
  | root => exact ⟨0, .root⟩
  | step hp _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .step hp hn⟩

private theorem depth_unique (T : G.LineTree r) {v : E} {a b : ℕ}
    (ha : AtDepth T.parent r v a) (hb : AtDepth T.parent r v b) : a = b := by
  induction ha generalizing b with
  | root =>
    cases hb with
    | root => rfl
    | step hp _ => rw [T.atRoot] at hp; cases hp
  | step hp _ ih =>
    cases hb with
    | root => rw [T.atRoot] at hp; cases hp
    | step hq h =>
      have he := Option.some.inj (hp.symm.trans hq)
      subst he
      exact congrArg Nat.succ (ih h)

private noncomputable def depth (T : G.LineTree r) (v : E) := (depth_exists T v).choose

private theorem depth_parent (T : G.LineTree r) {v w : E} (h : T.parent v = some w) :
    depth T v = depth T w + 1 :=
  depth_unique T (depth_exists T v).choose_spec (.step h (depth_exists T w).choose_spec)

variable [LinearOrder E]

/-- Remaining edges with no remaining children in the parent tree. -/
def leaves (T : G.LineTree r) (S : Finset E) : Finset E :=
  S.filter fun e => ∀ f ∈ S, T.parent f ≠ some e

theorem leaves_nonempty (T : G.LineTree r) (S : Finset E) (hS : S.Nonempty) :
    (leaves T S).Nonempty := by
  obtain ⟨f, hf, hm⟩ := Finset.exists_max_image S (depth T) hS
  exact ⟨f, Finset.mem_filter.mpr ⟨hf, fun g hg hh => by
    have := depth_parent T hh
    have := hm g hg
    omega⟩⟩

/-- The paper's deterministic inverse order, restricted to the remaining set. -/
def peel (T : G.LineTree r) (S : Finset E) : List E :=
  if h : S.Nonempty then
    let f := (leaves T S).min' (leaves_nonempty T S h)
    f :: peel T (S.erase f)
  else []
termination_by S.card
decreasing_by
  apply Finset.card_erase_lt_of_mem
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

theorem peel_perm (T : G.LineTree r) (S : Finset E) :
    (peel T S).Perm S.toList := by
  rw [peel]
  split
  next h =>
    let f := (leaves T S).min' (leaves_nonempty T S h)
    have hf : f ∈ S := (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
    exact ((peel_perm T (S.erase f)).cons f).trans
        (by simpa [hf] using (Finset.toList_insert (s := S.erase f) (a := f) (by simp)).symm)
  next h =>
    have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he]
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hf

variable [DecidableEq V]

/-- Group emitted entries by their row; the chronological order in each row is retained. -/
def writeRows (G : ArcGraph V E) (log : List (E × Option E)) (v : V) : List (Option E) :=
  (log.filter fun p => G.dst p.1 = v).map Prod.snd

omit [LinearOrder E] in
private theorem writeRows_cons (f : E) (g : Option E) (log : List (E × Option E)) (v : V) :
    writeRows G ((f, g) :: log) v =
      if G.dst f = v then g :: writeRows G log v else writeRows G log v := by
  by_cases h : G.dst f = v <;> simp [writeRows, h]

omit [LinearOrder E] in
private theorem undo_write (f : E) (g : Option E) (log : List (E × Option E)) :
    removeHead (G.dst f) (writeRows G ((f, g) :: log)) = writeRows G log := by
  funext v
  by_cases h : G.dst f = v
  · subst v
    simp [removeHead, writeRows_cons]
  · simp [removeHead, writeRows_cons, h, Ne.symm h]

variable [Fintype V]

/-- The transcript uniquely determines the original rows. -/
theorem DecodeTrace.writeRows_eq {S : Finset E} {rows : Rows V E} {log : List (E × Option E)}
    (t : DecodeTrace G S rows log) : writeRows G log = rows := by
  induction t with
  | nil h => exact funext fun v => (h v).symm
  | @cons S rows f g rest log _ _ head _ ih =>
    funext v
    have hv := congrFun ih v
    by_cases h : G.dst f = v
    · subst v
      simp [removeHead, head] at hv
      simp [writeRows_cons, head, hv]
    · simpa [removeHead, writeRows_cons, h, Ne.symm h] using hv

/-- Record a specified list of edge visits together with their actual parents. -/
def parentLog (T : G.LineTree r) (l : List E) : List (E × Option E) :=
  l.map fun f => (f, T.parent f)

private theorem eligible_eq_leaves (T : G.LineTree r) (l : List E) (S : Finset E)
    (hl : ∀ f, f ∈ l ↔ f ∈ S) :
    eligible S (writeRows G (parentLog T l)) = leaves T S := by
  ext f
  simp only [eligible, leaves, Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h g hg hgf
    apply h (G.dst g)
    simp [writeRows, parentLog, List.mem_map, List.mem_filter]
    exact ⟨g, ⟨(hl _).mpr hg, hgf⟩, rfl⟩
  · intro h v hv
    simp [writeRows, parentLog, List.mem_map, List.mem_filter] at hv
    obtain ⟨g, ⟨hg, hg'⟩, _⟩ := hv
    exact h g ((hl _).mp hg) hg'

/-- Writing a tree's parents in leaf-removal order gives rows which reproduce
the entire tree under the forward step rule. -/
theorem trace_encode (T : G.LineTree r) (S : Finset E) :
    let l := parentLog T (peel T S)
    DecodeTrace G S (writeRows G l) l := by
  have h := eligible_eq_leaves T (peel T S) S (fun f => (peel_perm T S).mem_iff.trans Finset.mem_toList)
  by_cases hS : S.Nonempty
  · rw [peel, dite_eq_left hS] at h ⊢
    let f := (leaves T S).min' (leaves_nonempty T S hS)
    have hf : f ∈ leaves T S := Finset.min'_mem _ _
    apply DecodeTrace.cons (rest := writeRows G (parentLog T (peel T (S.erase f))) (G.dst f))
    · rw [h]; exact hf
    · rw [h]; exact fun e he => Finset.min'_le _ _ he
    · simp [parentLog, writeRows_cons, f]
    · rw [show parentLog T (f :: peel T (S.erase f)) =
            (f, T.parent f) :: parentLog T (peel T (S.erase f)) from rfl, undo_write]
      exact trace_encode T (S.erase f)
  · rw [peel, dite_eq_right hS]
    have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    exact .nil (fun _ => rfl)
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mp hf).1

omit [DecidableEq V] [Fintype V] in
/-- Removing a leaf preserves the condition that a remaining edge's parent also remains. -/
private theorem erase_closed (T : G.LineTree r) {S : Finset E} {f : E} (hf : f ∈ leaves T S)
    (closed : ∀ x ∈ S, ∀ y, T.parent x = some y → y ∈ S) :
    ∀ x ∈ S.erase f, ∀ y, T.parent x = some y → y ∈ S.erase f := by
  intro x hx y hp
  have mem := (Finset.mem_erase.mp hx).2
  refine Finset.mem_erase.mpr ⟨?_, closed _ mem _ hp⟩
  rintro rfl
  exact (Finset.mem_filter.mp hf).2 x mem hp

omit [DecidableEq V] [Fintype V] in
private theorem root_leaf_alone (T : G.LineTree r) {S : Finset E} (hr : r ∈ leaves T S)
    (closed : ∀ x ∈ S, ∀ y, T.parent x = some y → y ∈ S) :
    ∀ x ∈ S, x = r := by
  intro x hx
  induction T.reaches x with
  | root => rfl
  | @step x e hp _ ih =>
    have he := ih (closed x hx e hp)
    exact False.elim ((Finset.mem_filter.mp hr).2 x hx (he ▸ hp))

omit [DecidableEq V] [Fintype V] in
theorem peel_parentOrder (T : G.LineTree r) (S : Finset E) (hS : S.Nonempty)
    (closed : ∀ x ∈ S, ∀ y, T.parent x = some y → y ∈ S) :
    ParentOrder (parentLog T (peel T S)) := by
  rw [peel, dite_eq_left hS]
  let f := (leaves T S).min' (leaves_nonempty T S hS)
  have hf : f ∈ leaves T S := Finset.min'_mem _ _
  have hmem := (Finset.mem_filter.mp hf).1
  change ParentOrder ((f, T.parent f) :: parentLog T (peel T (S.erase f)))
  cases hp : T.parent f with
  | none =>
    have isroot (v : E) (hn : T.parent v = none) : v = r := by
      cases T.reaches v with
      | root => rfl
      | step h _ => simp [hn] at h
    have hfr := isroot f hp
    rw [hfr] at hf ⊢
    have hem : S.erase r = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x h =>
      (Finset.mem_erase.mp h).1 (root_leaf_alone T hf closed x (Finset.mem_erase.mp h).2)
    rw [hem, peel]
    exact ParentOrder.root r
  | some g =>
    have hgf : g ≠ f := by rintro rfl; exact (Finset.mem_filter.mp hf).2 _ hmem hp
    have hg : g ∈ S.erase f := Finset.mem_erase.mpr ⟨hgf, closed f hmem g hp⟩
    refine .step ?_ (peel_parentOrder T (S.erase f) ⟨_, hg⟩ (erase_closed T hf closed))
    have hl := (peel_perm T (S.erase f)).mem_iff.mpr (Finset.mem_toList.mpr hg)
    simpa [parentLog, List.map_map, Function.comp_def] using hl
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hmem

private def rowParent (rows : Rows V E) (v : V) := (rows v).getLast?.join

omit [LinearOrder E] [DecidableEq V] [Fintype V] in
private theorem lift_reaches {p q : V → Option E} {v root : V}
    (h : ∀ x e, p x = some e → q x = some e) (walk : G.Reaches p root v) :
    G.Reaches q root v := by
  induction walk with
  | root => exact .root
  | step hp _ ih => exact .step (h _ _ hp) ih

private structure RowTree (G : ArcGraph V E) (root : V) (rows : Rows V E) : Prop where
  rootActive : rows root ≠ []
  atRoot : rowParent rows root = none
  source : ∀ v e, rowParent rows v = some e → G.src e = v
  reaches : ∀ v, rows v ≠ [] → G.Reaches (rowParent rows) root v
  shape : ∀ v, rows v = [] ∨ ∃ l : List E, rows v = l.map some ++ [rowParent rows v]

omit [LinearOrder E] [Fintype V] in
private theorem rowTree_cons (rows : Rows V E) {root : V} (old : RowTree G root rows)
    (v : V) (e : E) (src : G.src e = v) (active : rows (G.dst e) ≠ []) :
    RowTree G root (Function.update rows v (some e :: rows v)) := by
  let new := Function.update rows v (some e :: rows v)
  have same {w : V} (h : rows w ≠ []) : rowParent new w = rowParent rows w := by
    by_cases he : w = v
    · subst w
      cases hx : rows v with
      | nil => contradiction
      | cons a l => simp [rowParent, new, hx, List.getLast?_cons]
    · simp [rowParent, new, he]
  have extend : ∀ w g, rowParent rows w = some g → rowParent new w = some g := by
    intro w g hg
    rw [same]
    · exact hg
    · intro eq
      simp [rowParent, eq] at hg
  have here (hem : rows v = []) : rowParent new v = some e := by simp [rowParent, new, hem]
  refine ⟨?_, (same old.rootActive).trans old.atRoot, ?_, ?_, ?_⟩
  · by_cases h : root = v
    · simp [h]
    · simpa [new, h] using old.rootActive
  · intro w g hg
    by_cases h : w = v
    · subst w
      by_cases hem : rows v = []
      · rw [here hem] at hg
        exact (Option.some.inj hg) ▸ src
      · exact old.source v g ((same hem).symm.trans hg)
    · exact old.source w g (by simpa [rowParent, new, h] using hg)
  · intro w hw
    by_cases ha : rows w = []
    · have h : w = v := by by_contra hn; simp [hn, ha] at hw
      subst w
      exact .step (here ha) (lift_reaches extend (old.reaches _ active))
    · exact lift_reaches extend (old.reaches _ ha)
  · intro w
    by_cases h : w = v
    · subst w
      cases old.shape v with
      | inl hem => exact Or.inr ⟨[], by simp [hem, rowParent]⟩
      | inr h =>
        obtain ⟨l, hl⟩ := h
        have active : rows v ≠ [] := by simp [hl]
        exact Or.inr ⟨e :: l, by change new v = _; rw [same active]; simpa [new] using congrArg (some e :: ·) hl⟩
    · simpa [new, rowParent, h] using old.shape w


omit [LinearOrder E] [DecidableEq V] [Fintype V] in
private theorem parentLog_of_entries (T : G.LineTree r) (log : List (E × Option E))
    (hp : ∀ e g, (e,g) ∈ log → T.parent e = g) : parentLog T (log.map Prod.fst) = log := by
  induction log with
  | nil => rfl
  | cons a log ih =>
    obtain ⟨e,g⟩ := a
    exact List.cons.injEq .. |>.mpr
      ⟨congrArg (Prod.mk e) (hp e g (by simp)), ih (fun e g h => hp e g (.tail _ h))⟩

/-- Every valid transcript with these parent pointers peels the same leaves
and emits the same entries. This uniqueness gives the inverse round trip. -/
theorem DecodeTrace.eq_parentLog_peel {S : Finset E} {log : List (E × Option E)} {rows}
    (tr : DecodeTrace G S rows log) (T : G.LineTree r)
    (hp : ∀ e g, (e,g) ∈ log → T.parent e = g) : log = parentLog T (peel T S) := by
  have eligible_of {s rows l} (t : DecodeTrace G s rows l)
      (h : ∀ e g, (e,g) ∈ l → T.parent e = g) : eligible s rows = leaves T s := by
    rw [← t.writeRows_eq, ← parentLog_of_entries T l h]
    apply eligible_eq_leaves
    intro f
    rw [← t.edges.1, List.mem_toFinset]
  induction tr with
  | nil => rw [peel]; rfl
  | @cons s rows f g rest l hf least head tail ih =>
    have tr := DecodeTrace.cons hf least head tail
    have he := eligible_of tr hp
    have hm := (Finset.mem_filter.mp hf).1
    let hS : s.Nonempty := ⟨_,hm⟩
    have hmin : (leaves T s).min' (leaves_nonempty T s hS) = f := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (he ▸ hf)
      · exact least _ (he.symm ▸ (Finset.min'_mem _ _))
    rw [peel, dite_eq_left hS]
    simp only [hmin, parentLog, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and]
    exact ⟨(hp f g (by simp)).symm, ih (fun a b h => hp a b (.tail _ h))⟩

omit [LinearOrder E] [Fintype V] in
private theorem rows_cons_update (f : E) (g : Option E) (log : List (E × Option E)) :
    writeRows G ((f,g) :: log) =
      Function.update (writeRows G log) (G.dst f) (g :: writeRows G log (G.dst f)) := by
  funext v
  by_cases hv : v = G.dst f <;> simp [writeRows_cons, hv, Ne.symm]

omit [LinearOrder E] [Fintype V] in
private theorem active_of_entry {log : List (E × Option E)} {f : E} (hf : f ∈ log.map Prod.fst) :
    writeRows G log (G.dst f) ≠ [] := by
  obtain ⟨⟨_,g⟩, h, rfl⟩ := List.mem_map.mp hf
  exact List.ne_nil_of_mem (a := g) (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩)

omit [LinearOrder E] [Fintype V] in
private theorem recovered_rows {log : List (E × Option E)} (order : ParentOrder log)
    (T : G.LineTree r) (hp : ∀ f g, (f,g) ∈ log → T.parent f = g) :
    RowTree G (G.dst r) (writeRows G log) := by
  induction order with
  | root f =>
    have hroot (x : E) (hx : T.parent x = none) : x = r := by
      cases T.reaches x with
      | root => rfl
      | step he _ => simp [hx] at he
    obtain rfl := hroot f (hp f none (by simp))
    refine ⟨by simp [writeRows], by simp [rowParent, writeRows], ?_, ?_, ?_⟩
    · intro v e h
      by_cases hv : G.dst f = v <;> simp [rowParent, writeRows, hv] at h
    · intro v h
      by_cases hv : G.dst f = v
      · subst v; exact .root
      · simp [writeRows, hv] at h
    · intro v
      by_cases hv : G.dst f = v
      · exact Or.inr ⟨[], by simp [rowParent, writeRows, hv]⟩
      · exact Or.inl (by simp [writeRows, hv])
  | @step f g tail later _ ih =>
    rw [rows_cons_update]
    exact rowTree_cons _ (ih (fun a b h => hp a b (.tail _ h))) _ _
      (T.source (hp f _ (by simp))).symm (active_of_entry later)

variable [Fintype E]

omit [Fintype V] in
/-- The last entries of the inverse rows constitute an in-tree in the original graph.
The initial row lengths are exactly the indegrees, and all free entries are outgoing edges. -/
theorem encode_residual (T : G.LineTree r) (incoming : ∀ v, ∃ e, G.dst e = v) :
    ∃ T₀ : G.InTree (G.dst r),
      Residual G T₀ Finset.univ (writeRows G (parentLog T (peel T Finset.univ))) := by
  let l := peel T Finset.univ
  let log := parentLog T l
  have every (x : E) : x ∈ l := (peel_perm _ _).mem_iff.mpr (by simp)
  have hp (f : E) (g : Option E) : (f,g) ∈ log → T.parent f = g := by
    intro h
    obtain ⟨x,hx,he⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rfl
  have rt := recovered_rows (peel_parentOrder T Finset.univ ⟨r, by simp⟩ (by simp)) T hp
  have act (v : V) : writeRows G log v ≠ [] := by
    obtain ⟨e, rfl⟩ := incoming v
    apply active_of_entry (f := e)
    simpa [log, parentLog, List.map_map, Function.comp_def] using every e
  let tree : G.InTree (G.dst r) := ⟨rowParent (writeRows G log), rt.atRoot,
    fun {_ _} h => rt.source _ _ h, fun v => rt.reaches v (act v)⟩
  refine ⟨tree, ?_, ?_, rt.shape⟩
  · intro v
    let pred := fun e : E => decide (G.dst e = v)
    have hnodup := (peel_perm T Finset.univ).nodup_iff.mpr (Finset.nodup_toList _)
    have hd : (l.filter pred).Nodup := hnodup.filter _
    have hset : (l.filter pred).toFinset = Finset.univ.filter (fun e => G.dst e = v) := by
      ext e
      simp [pred, every]
    rw [← hset, List.toFinset_card_of_nodup hd]
    simp [writeRows, parentLog, List.filter_map, pred, l, Function.comp_def]
  · intro v e he
    constructor
    · simp
    · simp [writeRows, parentLog, List.mem_map, List.mem_filter] at he
      obtain ⟨x, ⟨_, h⟩, hv⟩ := he
      exact (T.source h).symm.trans hv

end DeBruijn.Bidkhori
