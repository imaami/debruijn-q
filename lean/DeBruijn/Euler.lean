module

public import Mathlib.Data.List.Cycle
public import Mathlib.Tactic.Linarith

/-!
# Euler circuits of a set of edges of a directed graph

A directed graph with loops and parallel edges is given by two maps `src dst : E → V` from
its edges to its vertices. Let `F` be a finite set of edges. `exists_euler_circuit` is
Euler's theorem in the form that Section 2 of the paper quotes from the literature: if `F`
has at every vertex as many edges coming in as going out, and `F` is connected, then `F` has
an Euler circuit, and the circuit can be made to begin with any given edge of `F`.

Connectedness is used in the form of a cut condition: for every proper nonempty part `S` of
`F` some edge of `S` and some edge of `F` outside `S` follow each other, in one of the two
orders. `cut_of_iterate` derives it from a map `φ : F → F` that sends every edge to an edge
that follows it and leads every edge to one fixed edge, which is how the paper proves
connectedness in Lemma 10 (`lem:facts`).
-/

@[expose] public section

namespace DeBruijn

open List

variable {V E : Type*}

/-- A trail of the edge set `F`: a list of different edges of `F` in which every edge starts
where the edge before it ends. -/
structure IsTrail (src dst : E → V) (F : Finset E) (l : List E) : Prop where
  nodup : l.Nodup
  sub : ∀ e ∈ l, e ∈ F
  chain : l.IsChain (fun e f => dst e = src f)

/-- If the first of the edges `P j`, `j = 0, 1, …` has a property and a later one does not,
there are two successive edges of which the first has it and the second does not. -/
theorem exists_step {P : ℕ → Prop} (h0 : P 0) {K : ℕ} (hK : ¬ P K) : ∃ j, P j ∧ ¬ P (j + 1) := by
  by_contra h
  push Not at h
  exact hK (Nat.rec h0 (fun j hj => h j hj) K)

/-- The cut condition for a set `F` of edges that a map `φ` leads to one edge `r`: `φ` maps
`F` into `F`, every edge is followed by its image, and `K` applications of `φ` lead every
edge of `F` to `r`. -/
theorem cut_of_iterate (src dst : E → V) (F : Finset E) (φ : E → E)
    (hφ : ∀ e ∈ F, φ e ∈ F) (hlink : ∀ e ∈ F, dst e = src (φ e)) (r : E) (K : ℕ)
    (hr : ∀ e ∈ F, φ^[K] e = r) :
    ∀ S ⊆ F, S.Nonempty → S ≠ F →
      ∃ e ∈ S, ∃ f ∈ F, f ∉ S ∧ (dst e = src f ∨ dst f = src e) := by
  intro S hSF hne hS
  have hiter : ∀ (j : ℕ) (e : E), e ∈ F → φ^[j] e ∈ F := by
    intro j
    induction j with
    | zero => intro e he; exact he
    | succ j ih => intro e he; rw [Function.iterate_succ_apply']; exact hφ _ (ih e he)
  obtain ⟨f₀, hf₀F, hf₀S⟩ : ∃ f ∈ F, f ∉ S := by
    by_contra h
    push Not at h
    exact hS (Finset.Subset.antisymm hSF h)
  obtain ⟨e₀, he₀⟩ := hne
  by_cases hrS : r ∈ S
  · -- walk from `f₀`, which is outside `S`, to `r`, which is inside
    obtain ⟨j, hj1, hj2⟩ := exists_step (P := fun j => φ^[j] f₀ ∉ S) hf₀S
      (K := K) (by rw [hr f₀ hf₀F]; exact fun h => h hrS)
    rw [not_not, Function.iterate_succ_apply'] at hj2
    exact ⟨_, hj2, _, hiter j f₀ hf₀F, hj1, Or.inr (hlink _ (hiter j f₀ hf₀F))⟩
  · -- walk from `e₀`, which is inside `S`, to `r`, which is outside
    obtain ⟨j, hj1, hj2⟩ := exists_step (P := fun j => φ^[j] e₀ ∈ S) he₀
      (K := K) (by rw [hr e₀ (hSF he₀)]; exact hrS)
    rw [Function.iterate_succ_apply'] at hj2
    exact ⟨_, hj1, _, hφ _ (hiter j e₀ (hSF he₀)), hj2, Or.inl (hlink _ (hiter j e₀ (hSF he₀)))⟩

variable [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
/-- On a walk, the edges into a vertex and the edges out of it are equally many, up to the
first and the last vertex of the walk. -/
theorem count_balance (src dst : E → V) (e : E) (l : List E)
    (h : (e :: l).IsChain (fun e f => dst e = src f)) (v : V) :
    (e :: l).countP (fun f => dst f = v) + (if src e = v then 1 else 0) =
      (e :: l).countP (fun f => src f = v) +
        (if dst ((e :: l).getLast (cons_ne_nil e l)) = v then 1 else 0) := by
  induction l generalizing e with
  | nil =>
    by_cases h1 : dst e = v <;> by_cases h2 : src e = v <;> simp [h1, h2]
  | cons e' l ih =>
    rw [isChain_cons_cons] at h
    have ih' := ih e' h.2
    have hd : dst e = v ↔ src e' = v := by rw [h.1]
    rw [countP_cons, countP_cons (l := e' :: l), getLast_cons (cons_ne_nil e' l)]
    by_cases h1 : src e' = v <;> by_cases h2 : src e = v <;>
      by_cases h3 : dst ((e' :: l).getLast (cons_ne_nil e' l)) = v <;>
      simp only [hd, h1, h2, h3, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true] at ih' ⊢ <;> omega

/-- A trail that is not closed can be made longer at its end, if `F` has as many edges into
every vertex as out of it. -/
theorem exists_edge_at_end (src dst : E → V) (F : Finset E)
    (hbal : ∀ v, (F.filter fun e => dst e = v).card = (F.filter fun e => src e = v).card)
    (e : E) (l : List E) (hl : IsTrail src dst F (e :: l))
    (hopen : dst ((e :: l).getLast (cons_ne_nil e l)) ≠ src e) :
    ∃ f ∈ F, f ∉ e :: l ∧ dst ((e :: l).getLast (cons_ne_nil e l)) = src f := by
  by_contra hcon
  push Not at hcon
  set v := dst ((e :: l).getLast (cons_ne_nil e l)) with hv
  have hb := count_balance src dst e l hl.chain v
  rw [ite_eq_right (fun h => hopen h.symm), ite_eq_left rfl] at hb
  -- every edge of `F` out of `v` is on the trail
  have h1 : (F.filter fun f => src f = v).card ≤ (e :: l).countP (fun f => src f = v) := by
    rw [countP_eq_length_filter]
    refine le_trans (Finset.card_le_card ?_) (toFinset_card_le _)
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [mem_toFinset, mem_filter]
    refine ⟨?_, by simpa using hf.2⟩
    by_contra hfl
    exact hcon f hf.1 hfl hf.2.symm
  -- the edges of the trail into `v` are edges of `F`
  have h2 : (e :: l).countP (fun f => dst f = v) ≤ (F.filter fun f => dst f = v).card := by
    rw [countP_eq_length_filter, ← toFinset_card_of_nodup (hl.nodup.filter _)]
    refine Finset.card_le_card ?_
    intro f hf
    rw [mem_toFinset, mem_filter] at hf
    rw [Finset.mem_filter]
    exact ⟨hl.sub f hf.1, by simpa using hf.2⟩
  have := hbal v
  omega

omit [DecidableEq E] in
/-- A closed walk can be turned so that it begins with any one of its edges. -/
theorem exists_rotation_head {R : E → E → Prop} {l : List E}
    (hc : Cycle.Chain R (l : Cycle E)) {e : E} (he : e ∈ l) :
    ∃ l' : List E, l ~r (e :: l') ∧ (e :: l').IsChain R ∧
      R ((e :: l').getLast (cons_ne_nil e l')) e := by
  obtain ⟨l₁, l₂, rfl⟩ := append_of_mem he
  have hrot : (l₁ ++ e :: l₂) ~r (e :: (l₂ ++ l₁)) := isRotated_append
  refine ⟨l₂ ++ l₁, hrot, ?_⟩
  rw [Cycle.coe_eq_coe.mpr hrot, Cycle.chain_coe_cons] at hc
  obtain ⟨h1, -, h3⟩ := isChain_append.mp (show IsChain R ((e :: (l₂ ++ l₁)) ++ [e]) from hc)
  exact ⟨h1, h3 _ (getLast?_eq_some_getLast (cons_ne_nil e (l₂ ++ l₁))) e (by simp)⟩

omit [DecidableEq E] in
/-- A closed walk can be turned so that it ends with any one of its edges. -/
theorem exists_rotation_last {R : E → E → Prop} {l : List E}
    (hc : Cycle.Chain R (l : Cycle E)) {e : E} (he : e ∈ l) :
    ∃ l' : List E, l ~r (l' ++ [e]) ∧ (l' ++ [e]).IsChain R := by
  obtain ⟨l₁, l₂, rfl⟩ := append_of_mem he
  have hrot : (l₁ ++ e :: l₂) ~r ((l₂ ++ l₁) ++ [e]) := by
    have : (l₁ ++ [e]) ++ l₂ ~r l₂ ++ (l₁ ++ [e]) := isRotated_append
    simpa using this
  refine ⟨l₂ ++ l₁, hrot, ?_⟩
  rw [Cycle.coe_eq_coe.mpr hrot, Cycle.chain_ne_nil R (by simp)] at hc
  exact (isChain_cons.mp hc).2

/-- A trail that is not an Euler circuit of `F` can be replaced by a longer one. -/
theorem exists_longer_trail (src dst : E → V) (F : Finset E)
    (hbal : ∀ v, (F.filter fun e => dst e = v).card = (F.filter fun e => src e = v).card)
    (hconn : ∀ S ⊆ F, S.Nonempty → S ≠ F →
      ∃ e ∈ S, ∃ f ∈ F, f ∉ S ∧ (dst e = src f ∨ dst f = src e))
    (e : E) (l : List E) (hl : IsTrail src dst F (e :: l))
    (h : ¬ (Cycle.Chain (fun e f => dst e = src f) ((e :: l : List E) : Cycle E) ∧
      (e :: l).toFinset = F)) :
    ∃ l' : List E, IsTrail src dst F l' ∧ l'.length = (e :: l).length + 1 := by
  by_cases hc : Cycle.Chain (fun e f => dst e = src f) ((e :: l : List E) : Cycle E)
  · -- the trail is closed, so it misses an edge, and the cut condition applies
    have hS : (e :: l).toFinset ≠ F := fun h' => h ⟨hc, h'⟩
    have hsub : (e :: l).toFinset ⊆ F := fun g hg => hl.sub g (mem_toFinset.mp hg)
    have hne : (e :: l).toFinset.Nonempty := ⟨e, by simp⟩
    obtain ⟨g, hg, f, hfF, hfS, hgf⟩ := hconn _ hsub hne hS
    rw [mem_toFinset] at hg hfS
    rcases hgf with hgf | hgf
    · obtain ⟨l', hrot, hch⟩ := exists_rotation_last hc hg
      refine ⟨(l' ++ [g]) ++ [f], ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [nodup_append]
        refine ⟨hrot.nodup_iff.mp hl.nodup, nodup_singleton f, ?_⟩
        intro a ha b hb
        rw [mem_singleton] at hb
        subst hb
        exact fun hab => hfS (hrot.mem_iff.mpr (hab ▸ ha))
      · intro a ha
        rw [mem_append, mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hl.sub a (hrot.mem_iff.mpr ha)
        · exact hfF
      · rw [isChain_append]
        refine ⟨hch, isChain_singleton f, ?_⟩
        intro x hx y hy
        rw [getLast?_concat, Option.mem_def, Option.some.injEq] at hx
        rw [head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx hy
        exact hgf
      · rw [length_append, length_singleton, hrot.perm.length_eq]
    · obtain ⟨l', hrot, hch, -⟩ := exists_rotation_head hc hg
      refine ⟨f :: g :: l', ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [nodup_cons]
        exact ⟨fun hf => hfS (hrot.mem_iff.mpr hf), hrot.nodup_iff.mp hl.nodup⟩
      · intro a ha
        rw [mem_cons] at ha
        rcases ha with rfl | ha
        · exact hfF
        · exact hl.sub a (hrot.mem_iff.mpr ha)
      · rw [isChain_cons_cons]
        exact ⟨hgf, hch⟩
      · rw [length_cons, hrot.perm.length_eq]
  · -- the trail is not closed, so it can be continued at its end
    have hopen : dst ((e :: l).getLast (cons_ne_nil e l)) ≠ src e := by
      intro hclosed
      apply hc
      rw [Cycle.chain_coe_cons]
      show IsChain _ ((e :: l) ++ [e])
      rw [isChain_append]
      refine ⟨hl.chain, isChain_singleton e, ?_⟩
      intro x hx y hy
      rw [getLast?_eq_some_getLast (cons_ne_nil e l), Option.mem_def, Option.some.injEq] at hx
      rw [head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      exact hclosed
    obtain ⟨f, hfF, hfl, hf⟩ := exists_edge_at_end src dst F hbal e l hl hopen
    refine ⟨(e :: l) ++ [f], ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [nodup_append]
      refine ⟨hl.nodup, nodup_singleton f, ?_⟩
      intro a ha b hb
      rw [mem_singleton] at hb
      subst hb
      exact fun hab => hfl (hab ▸ ha)
    · intro a ha
      rw [mem_append, mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hl.sub a ha
      · exact hfF
    · rw [isChain_append]
      refine ⟨hl.chain, isChain_singleton f, ?_⟩
      intro x hx y hy
      rw [getLast?_eq_some_getLast (cons_ne_nil e l), Option.mem_def, Option.some.injEq] at hx
      rw [head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      exact hf
    · rw [length_append, length_singleton]

/-- **Euler's theorem** for a finite set `F` of edges of a directed graph, which may have loops
and parallel edges. If `F` has at every vertex as many edges coming in as going out, and `F`
satisfies the cut condition, then for every edge `e₀` of `F` there is an Euler circuit of `F`
that begins with `e₀`: a list `e₀ :: l` of the edges of `F`, each exactly once, in which
every edge starts where the edge before it ends, and the last edge ends where `e₀` starts. -/
theorem exists_euler_circuit (src dst : E → V) (F : Finset E)
    (hbal : ∀ v, (F.filter fun e => dst e = v).card = (F.filter fun e => src e = v).card)
    (hconn : ∀ S ⊆ F, S.Nonempty → S ≠ F →
      ∃ e ∈ S, ∃ f ∈ F, f ∉ S ∧ (dst e = src f ∨ dst f = src e))
    {e₀ : E} (he₀ : e₀ ∈ F) :
    ∃ l : List E, (e₀ :: l).Nodup ∧ (e₀ :: l).toFinset = F ∧
      (e₀ :: l).IsChain (fun e f => dst e = src f) ∧
      dst ((e₀ :: l).getLast (cons_ne_nil e₀ l)) = src e₀ := by
  -- a closed trail through all of `F` exists: make a trail longer as long as possible
  have main : ∀ (d : ℕ) (e : E) (l : List E), IsTrail src dst F (e :: l) →
      F.card - (e :: l).length = d →
      ∃ (e' : E) (l' : List E), IsTrail src dst F (e' :: l') ∧
        Cycle.Chain (fun e f => dst e = src f) ((e' :: l' : List E) : Cycle E) ∧
        (e' :: l').toFinset = F := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro e l hl hd
      by_cases h : Cycle.Chain (fun e f => dst e = src f) ((e :: l : List E) : Cycle E) ∧
          (e :: l).toFinset = F
      · exact ⟨e, l, hl, h.1, h.2⟩
      · obtain ⟨l', hl', hlen⟩ := exists_longer_trail src dst F hbal hconn e l hl h
        have hle : l'.length ≤ F.card := by
          rw [← toFinset_card_of_nodup hl'.nodup]
          exact Finset.card_le_card fun g hg => hl'.sub g (mem_toFinset.mp hg)
        obtain ⟨e', l'', rfl⟩ : ∃ e' l'', l' = e' :: l'' := by
          cases l' with
          | nil => simp at hlen
          | cons e' l'' => exact ⟨e', l'', rfl⟩
        exact ih (F.card - (e' :: l'').length) (by omega) e' l'' hl' rfl
  obtain ⟨e', l', hl', hc, hF⟩ := main _ e₀ [] ⟨nodup_singleton e₀, by simpa using he₀,
    isChain_singleton e₀⟩ rfl
  have hmem : e₀ ∈ e' :: l' := by rw [← mem_toFinset, hF]; exact he₀
  obtain ⟨l, hrot, hch, hlast⟩ := exists_rotation_head hc hmem
  refine ⟨l, hrot.nodup_iff.mp hl'.nodup, ?_, hch, hlast⟩
  rw [← hF]
  exact (toFinset_eq_of_perm _ _ hrot.perm).symm

end DeBruijn
