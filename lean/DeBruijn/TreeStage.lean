module

public import DeBruijn.RootedTree
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Successive de Bruijn graphs

The vertices of `Gₘ` are words of length `m`. Appending or prepending a symbol
enumerates all outgoing or incoming edges. A word of length `m + 2` uniquely
joins a compatible pair of edges of `Gₘ`. These identifications transport
fixed-root spanning in-trees in both directions, including at stage zero.
-/

@[expose] public section

namespace DeBruijn

variable {α : Type*} {m : ℕ}

/-- An edge is a word, directed from its prefix to its suffix. -/
def deBruijnGraph (α : Type*) (m : ℕ) : ArcGraph (Fin m → α) (Fin (m + 1) → α) :=
  ⟨Fin.init, Fin.tail⟩

/-- Splitting an edge of the next stage into its overlapping prefix and suffix. -/
def stageLineEdgeEquiv :
    (Fin (m + 2) → α) ≃ {p : (Fin (m + 1) → α) × (Fin (m + 1) → α) //
            Fin.tail p.1 = Fin.init p.2} where
  toFun w := ⟨(Fin.init w, Fin.tail w), Fin.tail_init_eq_init_tail w⟩
  invFun p := Fin.cons (p.val.1 0) p.val.2
  left_inv w := Fin.cons_self_tail w
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply funext
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact (congrFun p.property i).symm
    · rfl

/-- A vertex's outgoing arcs are in bijection with the possible final symbols. -/
def stageOutgoingEquiv (v : Fin m → α) :
    α ≃ {w : Fin (m + 1) → α // Fin.init w = v} where
  toFun a := ⟨Fin.snoc v a, by simp⟩
  invFun w := w.val (Fin.last m)
  left_inv a := by simp
  right_inv w := by rcases w with ⟨w, rfl⟩; exact Subtype.ext (Fin.snoc_init_self w)

/-- A vertex's incoming arcs are in bijection with the possible first symbols. -/
def stageIncomingEquiv (v : Fin m → α) :
    α ≃ {w : Fin (m + 1) → α // Fin.tail w = v} where
  toFun a := ⟨Fin.cons a v, Fin.tail_cons ..⟩
  invFun w := w.val 0
  left_inv a := rfl
  right_inv w := by rcases w with ⟨w, rfl⟩; exact Subtype.ext (Fin.cons_self_tail w)

variable (r : Fin (m + 1) → α)

/-- A parent in the next stage specifies its successor in the line graph by its suffix. -/
def stageToLineTree (T : (deBruijnGraph α (m + 1)).InTree r) :
    (deBruijnGraph α m).LineTree r where
  parent v := (T.parent v).map Fin.tail
  atRoot := by simp [T.atRoot]
  source := by
    intro f g h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    have hf : Fin.init w = f := T.source hw
    subst f
    exact Fin.tail_init_eq_init_tail w
  reaches v := by
    induction T.reaches v with
    | root => exact .root
    | @step v w hp _ ih => exact .step (e := Fin.tail w) (by simp [hp]) ih

/-- Glue a line-graph vertex to its successor to recover the parent edge as a word. -/
def lineTreeToStage (T : (deBruijnGraph α m).LineTree r) :
    (deBruijnGraph α (m + 1)).InTree r where
  parent f := (T.parent f).map (Fin.cons (f 0))
  atRoot := by simp [T.atRoot]
  source := by
    intro f w h
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    have hfg : Fin.tail f = Fin.init g := T.source hg
    exact congrArg Prod.fst (congrArg Subtype.val
      (stageLineEdgeEquiv.right_inv ⟨(f, g), hfg⟩))
  reaches f := by
    induction T.reaches f with
    | root => exact .root
    | @step f g hp _ ih => exact .step (e := Fin.cons (f 0) g) (by simp [hp]) ih

/-- The line graph of `Gₘ` and the graph `Gₘ₊₁` have the same rooted spanning in-trees. -/
def stageLineTreeEquiv :
    (deBruijnGraph α (m + 1)).InTree r ≃ (deBruijnGraph α m).LineTree r where
  toFun := stageToLineTree r
  invFun := lineTreeToStage r
  left_inv T := by
    apply ArcGraph.ParentTree.ext
    funext f
    cases hf : T.parent f with
    | none => simp [lineTreeToStage, stageToLineTree, hf]
    | some w =>
      have hw : Fin.init w = f := T.source hf
      subst f
      simp only [lineTreeToStage, stageToLineTree, hf, Option.map_some, Option.some.injEq]
      exact Fin.cons_self_tail w
  right_inv T := by
    apply ArcGraph.ParentTree.ext
    funext f
    cases hf : T.parent f <;> simp [lineTreeToStage, stageToLineTree, hf]

end DeBruijn
