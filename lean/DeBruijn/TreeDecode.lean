module

public import DeBruijn.RootedTree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.OfFn

/-! # The forward tree-array elimination of Bidkhori and Kishore -/

@[expose] public section

namespace DeBruijn.Bidkhori

open Finset

variable {V E : Type*} [Fintype V] [DecidableEq V] [LinearOrder E]

abbrev Rows (V E : Type*) := V → List (Option E)

def removeHead (v : V) (rows : Rows V E) : Rows V E :=
  Function.update rows v (rows v).tail

def eligible (S : Finset E) (rows : Rows V E) : Finset E :=
  S.filter fun e => ∀ v, some e ∉ rows v

/-- A complete transcript of sigma, recording the entry removed by each edge.
The empty transcript closes exactly when no edges or entries remain. -/
inductive DecodeTrace (G : ArcGraph V E) :
    Finset E → Rows V E → List (E × Option E) → Prop where
  | nil {rows : Rows V E} (h : ∀ v, rows v = []) : DecodeTrace G ∅ rows []
  | cons {S : Finset E} {rows : Rows V E} {f : E} {g : Option E} {rest : List (Option E)}
      {log : List (E × Option E)} (ready : f ∈ eligible S rows)
      (least : ∀ e ∈ eligible S rows, f ≤ e) (head : rows (G.dst f) = g :: rest)
      (tail : DecodeTrace G (S.erase f) (removeHead (G.dst f) rows) log) :
      DecodeTrace G S rows ((f, g) :: log)

theorem DecodeTrace.deterministic {G : ArcGraph V E} {S rows a b}
    (ha : DecodeTrace G S rows a) (hb : DecodeTrace G S rows b) : a = b := by
  induction ha generalizing b with
  | nil _ =>
    cases hb with
    | nil => rfl
    | cons h _ _ _ => simp [eligible] at h
  | @cons S rows f g rest log hf hl hh _ ih =>
    cases hb with
    | nil => simp [eligible] at hf
    | @cons _ _ f' g' rest' log' hf' hl' hh' ht' =>
      obtain rfl := le_antisymm (hl _ hf') (hl' _ hf)
      rw [hh] at hh'
      obtain ⟨rfl, rfl⟩ := List.cons.inj hh'
      rw [ih ht']

/-- The invariants after deleting a prefix of a run. Each row is a suffix of
its original free entries followed by the original tree edge or root mark. -/
structure Residual (G : ArcGraph V E) {r : V} (T : G.InTree r)
    (S : Finset E) (rows : Rows V E) : Prop where
  size : ∀ v, (rows v).length = (S.filter fun e => G.dst e = v).card
  entry : ∀ v e, some e ∈ rows v → e ∈ S ∧ G.src e = v
  last : ∀ v, rows v = [] ∨ ∃ l : List E, rows v = l.map some ++ [T.parent v]

variable {G : ArcGraph V E} {r : V} {T : G.InTree r} {S : Finset E} {rows : Rows V E}

omit [Fintype V] [LinearOrder E] in
private theorem Residual.dst_active (h : Residual G T S rows) {f : E} (hf : f ∈ S) :
    rows (G.dst f) ≠ [] := by
  have hpos : 0 < (S.filter fun e => G.dst e = G.dst f).card :=
    Finset.card_pos.mpr ⟨f, by simp [hf]⟩
  intro eq
  simp [← h.size, eq] at hpos

omit [Fintype V] [LinearOrder E] in
private theorem Residual.root_active (h : Residual G T S rows) (hS : S.Nonempty) :
    rows r ≠ [] := by
  obtain ⟨e, he⟩ := hS
  have follow {v : V} (path : G.Reaches T.parent r v) : rows v ≠ [] → rows r ≠ [] := by
    induction path with
    | root => exact id
    | @step v f hp _ ih =>
      intro active
      obtain ⟨l, hl⟩ := (h.last v).resolve_left active
      exact ih (h.dst_active (h.entry v f (by simp [hl, hp])).1)
  exact follow (T.reaches (G.dst e)) (h.dst_active he)

private theorem Residual.has_ready (h : Residual G T S rows) (hS : S.Nonempty) :
    (eligible S rows).Nonempty := by
  classical
  let A := Finset.univ.biUnion (fun v : V => (rows v).toFinset)
  have hcard : A.card ≤ S.card := calc
    _ ≤ ∑ v, (rows v).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ v, (rows v).length := Finset.sum_le_sum fun v _ => List.toFinset_card_le _
    _ = S.card := by
      simp only [h.size]
      exact (Finset.card_eq_sum_card_fiberwise (f := G.dst) (s := S)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  by_contra! no
  have all : insert none (S.image some) ⊆ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · obtain ⟨l, hl⟩ := (h.last r).resolve_left (h.root_active hS)
      exact Finset.mem_biUnion.mpr ⟨r, by simp, by simp [hl, T.atRoot]⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      by_contra hh
      have hrdy : e ∈ eligible S rows := by
        refine Finset.mem_filter.mpr ⟨he, ?_⟩
        intro v hm
        exact hh (Finset.mem_biUnion.mpr ⟨v, by simp, by simpa using hm⟩)
      exact (Finset.notMem_empty e) (no ▸ hrdy)
  have hc := (Finset.card_le_card all).trans hcard
  simp [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Option.some_injective E)] at hc

private theorem Residual.remove (h : Residual G T S rows) {f : E} (hf : f ∈ eligible S rows) :
    Residual G T (S.erase f) (removeHead (G.dst f) rows) := by
  obtain ⟨hs, nocopy⟩ := Finset.mem_filter.mp hf
  constructor
  · intro v
    have erase : ((S.erase f).filter fun e => G.dst e = v) =
        (S.filter fun e => G.dst e = v).erase f := by ext; simp [and_assoc]
    rw [erase]
    by_cases hv : v = G.dst f
    · subst v
      simp [removeHead, h.size, Finset.card_erase_of_mem (by simp [hs] :
        f ∈ S.filter fun e => G.dst e = G.dst f)]
    · simp [removeHead, hv, h.size, Finset.erase_eq_of_notMem (by simp [Ne.symm hv] :
        f ∉ S.filter fun e => G.dst e = v)]
  · intro v e he
    have hm : some e ∈ rows v := by
      by_cases hv : v = G.dst f
      · subst v
        exact List.mem_of_mem_tail (by simpa [removeHead] using he)
      · simpa [removeHead, hv] using he
    have he' := h.entry v e hm
    exact ⟨Finset.mem_erase.mpr ⟨fun eq => nocopy v (eq ▸ hm), he'.1⟩, he'.2⟩
  · intro v
    by_cases hv : v = G.dst f
    · subst v
      obtain ⟨l, hl⟩ := (h.last _).resolve_left (h.dst_active hs)
      cases l with
      | nil => exact Or.inl (by simp [removeHead, hl])
      | cons e l => exact Or.inr ⟨l, by simp [removeHead, hl]⟩
    · simpa [removeHead, hv] using h.last v

/-- A root mark is popped only on the very last step. A nonempty residual
would still contain the original root mark in the row just exhausted. -/
private theorem Residual.last_step (h : Residual G T S rows) {f : E}
    (hf : f ∈ eligible S rows) {tail} (hm : rows (G.dst f) = none :: tail) :
    S.erase f = ∅ := by
  obtain ⟨l, hl⟩ := (h.last (G.dst f)).resolve_left (by simp [hm])
  rw [hm] at hl
  cases l with
  | cons e l => simp at hl
  | nil =>
    simp only [List.map_nil, List.nil_append, List.cons.injEq] at hl
    have hv : G.dst f = r := by
      cases T.reaches (G.dst f) with
      | root => rfl
      | step hp _ => simp [hp] at hl
    by_contra! hn
    have active := (h.remove hf).root_active hn
    apply active
    rw [← hv]
    simp [removeHead, hm, hl.2]

/-- If a parent occurs in the transcript then it is still to be taken; the
terminal marker is the only step without a parent. -/
inductive ParentOrder : List (E × Option E) → Prop where
  | root (f : E) : ParentOrder [(f, none)]
  | step {f g : E} {tail} (parent_later : g ∈ tail.map Prod.fst) (rest : ParentOrder tail) :
      ParentOrder ((f, some g) :: tail)

theorem DecodeTrace.edges {S rows log} (t : DecodeTrace G S rows log) :
    (log.map Prod.fst).toFinset = S ∧ (log.map Prod.fst).Nodup := by
  induction t with
  | nil => simp
  | @cons S rows f g _ log hf _ _ _ ih =>
    have h := (Finset.mem_filter.mp hf).1
    simp only [List.map_cons, List.toFinset_cons, ih.1, Finset.insert_erase h,
      List.nodup_cons, ih.2, and_true, true_and]
    intro hm
    have he : f ∈ (log.map Prod.fst).toFinset := by simpa using hm
    simp [ih.1] at he

theorem Residual.decode {S rows} (h : Residual G T S rows) :
    ∃ log, DecodeTrace G S rows log ∧ (S.Nonempty → ParentOrder log) ∧
      ∀ f g, (f, some g) ∈ log → G.dst f = G.src g := by
  classical
  induction S using Finset.strongInductionOn generalizing rows with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · let ready := eligible S rows
      have exists_ready := h.has_ready hs
      let f := ready.min' exists_ready
      have hf : f ∈ eligible S rows := Finset.min'_mem _ _
      obtain ⟨g, rest, hg⟩ := List.exists_cons_of_ne_nil (h.dst_active (Finset.mem_filter.mp hf).1)
      have hsub := Finset.erase_ssubset (Finset.mem_filter.mp hf).1
      obtain ⟨log, tr, order, compat⟩ := ih _ hsub (h.remove hf)
      refine ⟨(f, g) :: log, .cons hf (fun e he => ready.min'_le _ he) hg tr, ?_, ?_⟩
      · intro _
        cases g with
        | none =>
          have hem := h.last_step hf hg
          have eq := tr.edges
          rw [hem] at eq
          have nil : log = [] := by simpa using eq.1
          subst log
          exact .root _
        | some g =>
          have hm := (h.entry (G.dst f) g (by simp [hg])).1
          have ne : g ≠ f := by rintro rfl; exact (Finset.mem_filter.mp hf).2 (G.dst f) (by simp [hg])
          have hl : g ∈ S.erase f := by simp [ne, hm]
          have later : g ∈ (log.map Prod.fst).toFinset := tr.edges.1 ▸ hl
          exact .step (by simpa using later) (order ⟨g, hl⟩)
      · intro x y hxy
        rcases List.mem_cons.mp hxy with eq | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
          exact (h.entry (G.dst f) y (by simp [hg])).2.symm
        · exact compat x y hm
    · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      refine ⟨[], .nil ?_, by simp, by simp⟩
      intro v
      simpa using h.size v

/-- A complete transcript stores the line tree as an association list. -/
def logParent (log : List (E × Option E)) (e : E) : Option E :=
  (log.lookup e).join

omit [Fintype V] [DecidableEq V] in
private theorem logParent_entry {log : List (E × Option E)}
    (hn : (log.map Prod.fst).Nodup) {f g} (hm : (f,g) ∈ log) : logParent log f = g := by
  induction log with
  | nil => simp at hm
  | cons p tail ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hf, ht⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hm with eq | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      simp [logParent]
    · have ne : x ≠ f := by
        rintro rfl
        exact hf (List.mem_map.mpr ⟨(x,g),hm,rfl⟩)
      have hb : (f == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm ne)
      simpa only [logParent, List.lookup_cons, hb] using ih ht hm

omit [Fintype V] [DecidableEq V] [LinearOrder E] in
private theorem ParentOrder.connected {log : List (E × Option E)} (h : ParentOrder log)
    (p : E → Option E) (hp : ∀ f g, (f,g) ∈ log → p f = g) :
    ∃ r, p r = none ∧ log.getLast? = some (r, none) ∧
      ∀ f ∈ log.map Prod.fst, ArcGraph.ReachesVia id p r f := by
  induction h with
  | root r =>
    exact ⟨r, hp _ _ (by simp), rfl, fun f hf => by
      obtain rfl : f = r := by simpa using hf
      exact .root⟩
  | @step f g tail later _ ih =>
    obtain ⟨r, hr, hlast, reach⟩ := ih (fun e q hm => hp e q (List.mem_cons_of_mem _ hm))
    refine ⟨r, hr, ?_, ?_⟩
    · cases tail with
      | nil => simp at later
      | cons => exact hlast
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact .step (hp _ _ (by simp)) (reach g later)
      · exact reach x htail

/-- Transparent reference implementation of the least-ready elimination.
The fuel is the initial number of remaining edges. -/
def run (G : ArcGraph V E) : Nat → Finset E → Rows V E → Option (List (E × Option E))
  | 0, _, _ => some []
  | n + 1, S, rows => do
    let ready := eligible S rows
    if h : ready.Nonempty then
      let f := ready.min' h
      let g ← (rows (G.dst f)).head?
      let log ← run G n (S.erase f) (removeHead (G.dst f) rows)
      return (f, g) :: log
    else none

theorem DecodeTrace.run_eq {S rows log} (tr : DecodeTrace G S rows log) :
    run G S.card S rows = some log := by
  induction tr with
  | nil => rfl
  | @cons S rows f g rest log hf least head _ ih =>
    have hs : f ∈ S := (Finset.mem_filter.mp hf).1
    have hc : S.card = (S.erase f).card + 1 := (Finset.card_erase_add_one hs).symm
    have hne : (eligible S rows).Nonempty := ⟨f,hf⟩
    have eq : (eligible S rows).min' hne = f :=
      le_antisymm (Finset.min'_le _ _ hf) (least _ (Finset.min'_mem _ _))
    simp [hc, run, hne, eq, head, ih]

/-- Read the root and the parent table in the transcript emitted by the
reference implementation. Failure is unreachable on an initialized tree array. -/
def runTree (G : ArcGraph V E) (S : Finset E) (rows : Rows V E) :
    Option (E × (E → Option E)) := do
  let log ← run G S.card S rows
  let last ← log.getLast?
  return (last.1, logParent log)

variable [Fintype E]

theorem Residual.decode_tree_spec (h : Residual G T Finset.univ rows)
    (edges : (Finset.univ : Finset E).Nonempty) :
    ∃ (root : E) (L : G.LineTree root) (log : List (E × Option E)), DecodeTrace G Finset.univ rows log ∧
      (∀ e p, (e,p) ∈ log → L.parent e = p) ∧
      runTree G Finset.univ rows = some (root,L.parent) := by
  obtain ⟨log, tr, ord, src⟩ := h.decode
  have key := tr.edges
  have entries : ∀ e p, (e,p) ∈ log → logParent log e = p :=
    fun _ _ hm => logParent_entry key.2 hm
  obtain ⟨root, hr, hlast, reaches⟩ := (ord edges).connected _ entries
  have all : ∀ e : E, e ∈ log.map Prod.fst := by
    intro e
    apply List.mem_toFinset.mp
    simp [key.1]
  let L : G.LineTree root := {
    parent := logParent log
    atRoot := hr
    source := by
      intro f g hg
      obtain ⟨⟨x,q⟩, hm, rfl⟩ := List.mem_map.mp (all f)
      have eq := (entries x q hm).symm.trans hg
      exact src x g (eq ▸ hm)
    reaches := fun e => reaches e (all e) }
  exact ⟨root, L, log, tr, entries, by unfold runTree; rw [tr.run_eq]; simp [hlast, L]⟩

theorem Residual.decode_tree (h : Residual G T Finset.univ rows)
    (edges : (Finset.univ : Finset E).Nonempty) :
    ∃ (root : E) (L : G.LineTree root) (log : List (E × Option E)), DecodeTrace G Finset.univ rows log ∧
      ∀ e p, (e,p) ∈ log → L.parent e = p := by
  obtain ⟨root, L, log, tr, parents, _⟩ := h.decode_tree_spec edges
  exact ⟨root, L, log, tr, parents⟩

end DeBruijn.Bidkhori
