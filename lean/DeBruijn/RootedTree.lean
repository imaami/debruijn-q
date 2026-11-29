module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card

/-!
# Prescribing the root in a line graph

An in-tree records the outgoing edge at every nonroot vertex. Edge names are
retained, so parallel edges and loops are allowed. The inductive termination
condition gives a finite path from every vertex to the root.

The graph operation in Lemma 22 of the paper redirects one edge to a fresh
sink. We give the two tree equivalences in the proof, including the case when
the redirected edge was a loop.
-/

@[expose] public section

namespace DeBruijn

structure ArcGraph (V E : Type*) where
  src : E → V
  dst : E → V

namespace ArcGraph

variable {V E : Type*}

/-- Finitely many parent steps lead from the indicated vertex to the root. -/
inductive ReachesVia (dst : E → V) (parent : V → Option E) (r : V) : V → Prop
  | root : ReachesVia dst parent r r
  | step {v e} : parent v = some e → ReachesVia dst parent r (dst e) →
      ReachesVia dst parent r v

abbrev Reaches (G : ArcGraph V E) := ReachesVia G.dst

/-- `allowed v e` specifies the outgoing edge choices available at vertex `v`. -/
@[ext] structure ParentTree (dst : E → V) (allowed : V → E → Prop) (r : V) where
  parent : V → Option E
  atRoot : parent r = none
  source : ∀ {v e}, parent v = some e → allowed v e
  reaches : ∀ v, ReachesVia dst parent r v

abbrev InTree (G : ArcGraph V E) (r : V) :=
  ParentTree G.dst (fun v e => G.src e = v) r

/-- In the line graph the vertices are edges and a successor is uniquely
specified by the next edge. -/
abbrev LineTree (G : ArcGraph V E) (r : E) :=
  ParentTree id (fun f g => G.dst f = G.src g) r

theorem ParentTree.root_of_no_exit {dst : E → V} {allowed : V → E → Prop} {r v : V}
    (T : ParentTree dst allowed r) (h : ∀ e, ¬ allowed v e) : v = r := by
  cases T.reaches v with
  | root => rfl
  | step hp _ => exact False.elim (h _ (T.source hp))

variable (G : ArcGraph V E) [DecidableEq E] (edge : E)

/-- `none` is the fresh vertex. Only `edge` changes its destination. -/
def redirect : ArcGraph (Option V) E where
  src f := some (G.src f)
  dst f := if f = edge then none else some (G.dst f)

@[simp] theorem redirect_src (f : E) : (G.redirect edge).src f = some (G.src f) := rfl

@[simp] theorem redirect_hit : (G.redirect edge).dst edge = none := by simp [redirect]

theorem redirect_miss {f : E} (h : f ≠ edge) :
    (G.redirect edge).dst f = some (G.dst f) := by simp [redirect, h]

theorem redirect_tree_root {r : Option V} (T : (G.redirect edge).InTree r) : none = r :=
  T.root_of_no_exit (fun _ => by simp)

theorem redirect_line_root {r : E} (T : (G.redirect edge).LineTree r) : edge = r :=
  T.root_of_no_exit (fun _ => by simp)

/-- Every tree uses the redirected edge, including when it originally was a loop. -/
theorem redirect_forced (T : (G.redirect edge).InTree none) :
    T.parent (some (G.src edge)) = some edge := by
  have aux {w : Option V} (walk : (G.redirect edge).Reaches T.parent none w) :
      w ≠ none → T.parent (some (G.src edge)) = some edge := by
    induction walk with
    | root => simp
    | @step v f hp _ ih =>
      intro _
      by_cases hf : f = edge
      · subst f
        have hv := T.source hp
        exact (redirect_src G edge edge ▸ hv) ▸ hp
      · exact ih (by simp [redirect_miss G edge hf])
  exact aux (T.reaches (some (G.src edge))) (by simp)

variable [DecidableEq V]

def extendParent (p : V → Option E) : Option V → Option E
  | none => none
  | some v => if v = G.src edge then some edge else p v

/-- Add the edge from the old root into the new sink. -/
def extendTree (T : G.InTree (G.src edge)) : (G.redirect edge).InTree none where
  parent := extendParent G edge T.parent
  atRoot := rfl
  source := by
    intro w f hp
    cases w with
    | none => cases hp
    | some v =>
      by_cases hv : v = G.src edge
      · subst v
        have hf : edge = f := by simpa [extendParent] using hp
        subst f
        rfl
      · exact congrArg some (T.source (by simpa [extendParent, hv] using hp))
  reaches := by
    intro w
    cases w with
    | none => exact .root
    | some v =>
      have aux {x : V} (walk : G.Reaches T.parent (G.src edge) x) :
          (G.redirect edge).Reaches (extendParent G edge T.parent) none (some x) := by
        induction walk with
        | root => exact .step (e := edge) (by simp [extendParent]) (by rw [redirect_hit]; exact .root)
        | @step x f hp _ ih =>
          have hx : x ≠ G.src edge := fun heq => by
            rw [heq, T.atRoot] at hp
            cases hp
          have hf : f ≠ edge := fun heq => hx (heq ▸ (T.source hp).symm)
          exact .step (by simpa [extendParent, hx] using hp) (by rw [redirect_miss G edge hf]; exact ih)
      exact aux (T.reaches v)

def restrictParent (q : Option V → Option E) (v : V) : Option E :=
  if v = G.src edge then none else q (some v)

/-- Delete the unique edge into the new sink, making its source the root. -/
def restrictTree (T : (G.redirect edge).InTree none) : G.InTree (G.src edge) where
  parent := restrictParent G edge T.parent
  atRoot := by simp [restrictParent]
  source := by
    intro v f hp
    by_cases hv : v = G.src edge
    · simp [restrictParent, hv] at hp
    · exact Option.some.inj (T.source (by simpa [restrictParent, hv] using hp))
  reaches := by
    intro v
    have aux {w : Option V} (walk : (G.redirect edge).Reaches T.parent none w) :
        ∀ x, w = some x → G.Reaches (restrictParent G edge T.parent) (G.src edge) x := by
      induction walk with
      | root => simp
      | @step w f hp _ ih =>
        intro x hw
        subst w
        by_cases hx : x = G.src edge
        · subst x; exact .root
        · have hsrc : G.src f = x := Option.some.inj (T.source hp)
          have hf : f ≠ edge := fun h => hx (h ▸ hsrc.symm)
          exact .step (by simpa [restrictParent, hx] using hp) (ih _ (redirect_miss G edge hf))
    exact aux (T.reaches (some v)) v rfl

/-- The first tree correspondence of the fixed-root lemma. -/
def redirectTreeEquiv : G.InTree (G.src edge) ≃ (G.redirect edge).InTree none where
  toFun := extendTree G edge
  invFun := restrictTree G edge
  left_inv T := by
    apply ParentTree.ext
    funext v
    by_cases hv : v = G.src edge
    · simp [restrictTree, restrictParent, hv, T.atRoot]
    · simp [restrictTree, restrictParent, extendTree, extendParent, hv]
  right_inv T := by
    apply ParentTree.ext
    funext w
    cases w with
    | none => exact T.atRoot.symm
    | some v =>
      by_cases hv : v = G.src edge
      · simp [extendTree, extendParent, hv, redirect_forced G edge T]
      · simp [extendTree, extendParent, restrictTree, restrictParent, hv]

omit [DecidableEq V] in
/-- The second tree correspondence. The deleted line-graph arcs all leave
the prescribed root, which has no parent. -/
def redirectLineEquiv : G.LineTree edge ≃ (G.redirect edge).LineTree edge where
  toFun T :=
    { parent := T.parent, atRoot := T.atRoot, reaches := T.reaches
      source := by
        intro f g hp
        have hf : f ≠ edge := fun h => by rw [h, T.atRoot] at hp; cases hp
        rw [redirect_miss G edge hf, redirect_src]
        exact congrArg some (T.source hp) }
  invFun T :=
    { parent := T.parent, atRoot := T.atRoot, reaches := T.reaches
      source := by
        intro f g hp
        have hf : f ≠ edge := fun h => by rw [h, T.atRoot] at hp; cases hp
        exact Option.some.inj (by simpa [redirect_miss G edge hf] using T.source hp) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- If a graph has only one possible tree root, dropping the root tag loses no data. -/
def onlyRootEquiv {X : Type*} (F : X → Type*) (r : X)
    (unique : ∀ x, F x → r = x) : (Σ x, F x) ≃ F r where
  toFun t := (unique t.1 t.2).symm ▸ t.2
  invFun t := ⟨r, t⟩
  left_inv := by
    rintro ⟨x, t⟩
    cases unique x t
    rfl
  right_inv _ := rfl

section degrees

variable [Fintype E]

/-- Parallel incoming edges count separately. -/
def indegree (G : ArcGraph V E) (v : V) : ℕ :=
  (Finset.univ.filter (fun f => G.dst f = v)).card

theorem indegree_redirect_sink : (G.redirect edge).indegree none = 1 := by
  unfold indegree
  have h : Finset.univ.filter (fun f => (G.redirect edge).dst f = none) = {edge} := by
    ext f
    by_cases hf : f = edge <;> simp [redirect, hf]
  rw [h, Finset.card_singleton]

theorem indegree_redirect_old (v : V) :
    (G.redirect edge).indegree (some v) =
      G.indegree v - (if v = G.dst edge then 1 else 0) := by
  unfold indegree
  have h : Finset.univ.filter (fun f => (G.redirect edge).dst f = some v) =
      (Finset.univ.filter (fun f => G.dst f = v)).erase edge := by
    ext f
    by_cases hf : f = edge <;> simp [redirect, hf]
  rw [h]
  by_cases hv : v = G.dst edge
  · rw [ite_eq_left hv, Finset.card_erase_of_mem (by simp [hv])]
  · rw [ite_eq_right hv, Finset.erase_eq_of_notMem (by simpa using Ne.symm hv), Nat.sub_zero]

end degrees

/-- The entries before the terminal symbol in every tree-array list. At the
root the terminal symbol is the mark; elsewhere it is the tree edge. -/
abbrev FreeEntries (G : ArcGraph V E) (indeg : V → ℕ) :=
  (v : V) → Fin (indeg v - 1) → {f : E // G.src f = v}

variable [Fintype E]

/-- The free slots at the end vertex of the redirected edge decrease by one.
The new sink has a single terminal mark and no free slots. -/
def redirectEntriesEquiv :
    (G.redirect edge).FreeEntries (G.redirect edge).indegree ≃
      G.FreeEntries (fun v => G.indegree v - if v = G.dst edge then 1 else 0) where
  toFun input v i :=
    let j := Fin.cast (congrArg (· - 1) (indegree_redirect_old G edge v)).symm i
    ⟨(input (some v) j).1, Option.some.inj (input (some v) j).2⟩
  invFun input w := match w with
    | none => fun j => (Nat.not_lt_zero j.val (by simpa [indegree_redirect_sink] using j.isLt)).elim
    | some v => fun j =>
      let i := Fin.cast (congrArg (· - 1) (indegree_redirect_old G edge v)) j
      ⟨(input v i).1, congrArg some (input v i).2⟩
  left_inv input := by
    funext w j
    cases w with
    | none => exact (Nat.not_lt_zero j.val (by simpa [indegree_redirect_sink] using j.isLt)).elim
    | some v => rfl
  right_inv input := rfl

/-- Tree arrays store a tagged root, a tree and all entries before the terminal
entries. For graphs with positive indegree this is exactly the list description. -/
abbrev TreeArray (G : ArcGraph V E) :=
  (Σ r, G.InTree r) × G.FreeEntries G.indegree

/-- Fixed-root specialization of an all-roots line-graph bijection on the
redirected graph. This isolates the use of Bidkhori–Kishore's theorem in
Lemma 22. Its positive-indegree hypothesis can be discharged separately. -/
def fixedRootFromLineBijection
    (bk : (G.redirect edge).TreeArray ≃ (Σ f, (G.redirect edge).LineTree f)) :
    (G.InTree (G.src edge) ×
        G.FreeEntries (fun v => G.indegree v - if v = G.dst edge then 1 else 0)) ≃
      G.LineTree edge :=
  let H := G.redirect edge
  let trees := onlyRootEquiv H.InTree none (fun _ T => redirect_tree_root G edge T)
  let lines := onlyRootEquiv H.LineTree edge (fun _ T => redirect_line_root G edge T)
  (((redirectTreeEquiv G edge).trans trees.symm).prodCongr
      (redirectEntriesEquiv G edge).symm).trans
    (bk.trans (lines.trans (redirectLineEquiv G edge).symm))

theorem redirect_positive_indegree (all : ∀ v, 0 < G.indegree v)
    (other : 2 ≤ G.indegree (G.dst edge)) (w : Option V) :
    0 < (G.redirect edge).indegree w := by
  cases w with
  | none => simp [indegree_redirect_sink]
  | some v =>
    rw [indegree_redirect_old]
    by_cases h : v = G.dst edge
    · rw [ite_eq_left h, h]
      omega
    · simpa [h] using all v

end ArcGraph
end DeBruijn
