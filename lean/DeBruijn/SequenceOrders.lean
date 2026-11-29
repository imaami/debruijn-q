import DeBruijn.BestTour
import DeBruijn.TreeBijection
import DeBruijn.SequenceCode
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fintype.Perm

/-! # Tree codes and independent local orders for Corollary 24 -/

namespace DeBruijn.SequenceCode

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

private abbrev LocalList (P : E → Prop) :=
  {l : List E // l.Nodup ∧ ∀ e, e ∈ l ↔ P e}

private def listEnum {P : E → Prop} (l : LocalList P) : Fin l.val.length ≃ {e // P e} :=
  (l.property.1.getEquiv l.val).trans (Equiv.subtypeEquivRight l.property.2)

private theorem listLen {P : E → Prop} {d : ℕ} (b : Fin d ≃ {e // P e}) (l : LocalList P) :
    l.val.length = d := by
  simpa using Fintype.card_congr ((listEnum l).trans b.symm)

private def enumerate {P : E → Prop} {d : ℕ} (b : Fin d ≃ {e // P e})
    (p : Equiv.Perm (Fin d)) : LocalList P := by
  refine ⟨List.ofFn (fun i => (b (p i)).val), List.nodup_ofFn_ofInjective ?_, ?_⟩
  · exact Subtype.val_injective.comp (b.injective.comp p.injective)
  · intro e
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      exact (b (p i)).property
    · intro he
      exact ⟨p.symm (b.symm ⟨e,he⟩), by simp⟩

private def localEquiv {P : E → Prop} {d : ℕ} (b : Fin d ≃ {e // P e}) :
    Equiv.Perm (Fin d) ≃ LocalList P where
  toFun := enumerate b
  invFun l := ((finCongr (listLen b l).symm).trans (listEnum l)).trans b.symm
  left_inv p := by
    apply Equiv.ext
    intro i
    apply b.injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    apply Subtype.ext
    exact List.getElem_ofFn (f := fun i => (b (p i)).val) (by simp)
  right_inv l := by
    apply Subtype.ext
    apply List.ext_getElem
    · simpa [enumerate] using (listLen b l).symm
    · intro i h₁ h₂
      simp only [enumerate, List.getElem_ofFn, Equiv.trans_apply, Equiv.apply_symm_apply]
      rfl

private def distinguished {G : ArcGraph V E} {f : E} (T : G.InTree (G.src f)) (v : V) : E :=
  (T.parent v).getD f

omit [DecidableEq V] [DecidableEq E] in
private theorem parent_nonroot {G : ArcGraph V E} {f : E} (T : G.InTree (G.src f))
    {v : V} (hv : v ≠ G.src f) : T.parent v = some (distinguished T v) := by
  cases hp : T.parent v with
  | none =>
    cases T.reaches v with
    | root => exact (hv rfl).elim
    | step h _ => simp [hp] at h
  | some e => simp [distinguished,hp]

omit [DecidableEq V] [DecidableEq E] in
private theorem src_distinguished {G : ArcGraph V E} {f : E} (T : G.InTree (G.src f)) (v : V) :
    G.src (distinguished T v) = v := by
  by_cases hv : v = G.src f
  · simp [hv,distinguished,T.atRoot]
  · exact T.source (parent_nonroot T hv)

private def insertFixed (atRoot : Bool) (e : E) (free : List E) : List E :=
  if atRoot then e :: free else free ++ [e]

private def stripFixed (atRoot : Bool) (l : List E) : List E :=
  if atRoot then l.tail else l.dropLast

omit [DecidableEq E] in
private theorem strip_insert (b : Bool) (e : E) (l : List E) :
    stripFixed b (insertFixed b e l) = l := by cases b <;> simp [stripFixed,insertFixed]

variable {G : ArcGraph V E} {f : E} {d : ℕ}

private abbrev Basis (G : ArcGraph V E) (d : ℕ) :=
  ∀ (v : V) (e : E), G.src e = v → Fin d ≃ {g : E // G.src g = v ∧ g ≠ e}

private def fullRows (b : Basis G d) (T : G.InTree (G.src f)) (p : V → Equiv.Perm (Fin d))
    (v : V) : List E :=
  insertFixed (decide (v = G.src f)) (distinguished T v)
    (enumerate (b v _ (src_distinguished T v)) (p v)).val

omit [DecidableEq E] in
private theorem full_last (b : Basis G d) (T : G.InTree (G.src f)) (p : V → Equiv.Perm (Fin d)) :
    Best.lastExit (G.src f) (fullRows b T p) = T.parent := by
  funext v
  by_cases hv : v = G.src f
  · simp [Best.lastExit,hv,T.atRoot]
  · rw [parent_nonroot T hv]
    simp [Best.lastExit,hv,fullRows,insertFixed]

omit [DecidableEq E] in
private theorem full_valid (b : Basis G d) (T : G.InTree (G.src f)) (p : V → Equiv.Perm (Fin d)) :
    Best.IsOrder G f (fullRows b T p) := by
  have perm v := (enumerate (b v _ (src_distinguished T v)) (p v)).property
  constructor
  · intro v
    let l := (enumerate (b v _ (src_distinguished T v)) (p v)).val
    have free : distinguished T v ∉ l := fun h => ((perm v).2 _ |>.mp h).2 rfl
    change (insertFixed _ _ l).Nodup
    by_cases hv : v = G.src f
    · exact List.nodup_cons.mpr ⟨free, (perm v).1⟩ |> (by simpa [insertFixed,hv] using ·)
    · simp only [insertFixed,hv,decide_false,Bool.false_eq_true,↓reduceIte]
      exact List.nodup_append.mpr ⟨(perm v).1, by simp, fun e he z hz eq =>
        free ((by simpa using hz : z = distinguished T v) ▸ eq ▸ he)⟩
  · intro v e
    by_cases hv : v = G.src f <;> simp only [fullRows, insertFixed, hv, decide_true,
      decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_append,
      (perm v).2] <;> have := src_distinguished T v <;> grind
  · simp [fullRows,insertFixed,distinguished,T.atRoot]
  · rw [full_last]
    exact T.reaches

omit [DecidableEq E] in
private theorem shape {rows : V → List E} (h : Best.IsOrder G f rows) (v : V) :
    ∃ l, rows v = insertFixed (decide (v = G.src f)) (distinguished h.tree v) l := by
  by_cases hv : v = G.src f
  · subst v
    simpa [insertFixed,distinguished,h.tree.atRoot] using List.head?_eq_some_iff.mp h.head
  · have hp := parent_nonroot h.tree hv
    change Best.lastExit (G.src f) rows v = _ at hp
    rw [Best.lastExit, ite_eq_right hv] at hp
    simpa [hv,insertFixed] using List.getLast?_eq_some_iff.mp hp

private def freeOf {rows : V → List E} (h : Best.IsOrder G f rows) (v : V) :
    LocalList (fun e => G.src e = v ∧ e ≠ distinguished h.tree v) := by
  refine ⟨stripFixed (decide (v = G.src f)) (rows v), ?_⟩
  obtain ⟨l, he⟩ := shape h v
  rw [he, strip_insert]
  have hn := h.nodup v
  have mem := h.mem v
  rw [he] at hn
  simp_rw [he] at mem
  have hd : l.Nodup ∧ distinguished h.tree v ∉ l := by
    by_cases hv : v = G.src f
    · exact (by simpa [insertFixed,hv] using hn : _ ∧ _).symm
    · change (insertFixed _ _ _).Nodup at hn
      simp [insertFixed,hv,List.nodup_append] at hn
      grind
  refine ⟨hd.1, fun e => ?_⟩
  have mem' : e = distinguished h.tree v ∨ e ∈ l ↔ G.src e = v := by
    by_cases hv : v = G.src f <;> simpa [insertFixed,hv,or_comm] using mem e
  grind

private def pack (b : Basis G d) (x : G.InTree (G.src f) × (V → Equiv.Perm (Fin d))) :
    {rows // Best.IsOrder G f rows} :=
  ⟨fullRows b x.1 x.2, full_valid b x.1 x.2⟩

private theorem pack_inj (b : Basis G d) : Function.Injective (pack (f := f) b) := by
  rintro ⟨T,p⟩ ⟨U,q⟩ h
  have eq : fullRows b T p = fullRows b U q := congrArg Subtype.val h
  have hT : T = U := ArcGraph.ParentTree.ext
    ((full_last b T p).symm.trans (eq ▸ full_last b U q))
  subst U
  have pq : p = q := by
    funext v
    apply (localEquiv (b v _ (src_distinguished T v))).injective
    apply Subtype.ext
    have := congrArg (stripFixed (decide (v = G.src f))) (congrFun eq v)
    change (enumerate (b v _ (src_distinguished T v)) (p v)).val =
      (enumerate (b v _ (src_distinguished T v)) (q v)).val
    simpa only [fullRows, strip_insert] using this
  rw [pq]

private def unpack (b : Basis G d) (q : {rows // Best.IsOrder G f rows}) :
    G.InTree (G.src f) × (V → Equiv.Perm (Fin d)) :=
  ⟨q.property.tree, fun v =>
    (localEquiv (b v _ (src_distinguished q.property.tree v))).symm (freeOf q.property v)⟩

private theorem pack_unpack (b : Basis G d) (q : {rows // Best.IsOrder G f rows}) :
    pack b (unpack b q) = q := by
  apply Subtype.ext
  funext v
  let basis := b v _ (src_distinguished q.property.tree v)
  have e := congrArg Subtype.val ((localEquiv basis).apply_symm_apply (freeOf q.property v))
  change insertFixed _ _ ((localEquiv basis) ((localEquiv basis).symm (freeOf q.property v))).val =
    q.val v
  rw [e]
  change insertFixed _ _ (stripFixed _ _) = q.val v
  obtain ⟨l,hl⟩ := shape q.property v
  rw [hl,strip_insert]
  rfl

private def treeOrders (G : ArcGraph V E) (f : E) (b : Basis G d) :
    (G.InTree (G.src f) × (V → Equiv.Perm (Fin d))) ≃ {rows // Best.IsOrder G f rows} where
  toFun := pack b
  invFun := unpack b
  left_inv x := pack_inj b (pack_unpack b (pack b x))
  right_inv := pack_unpack b

private def letterBasis (d m : ℕ) : Basis (deBruijnGraph (Fin (d+1)) m) d := by
  intro v e he
  let outgoing := stageOutgoingEquiv v
  let z : {g : Fin (m+1) → Fin (d+1) // Fin.init g = v} := ⟨e,he⟩
  let a := outgoing.symm z
  refine (finSuccAboveEquiv a).trans ((outgoing.subtypeEquiv (p := fun i => i ≠ a)
    (q := fun x => x.val ≠ e) ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter (fun g => Fin.init g = v) (fun g => g ≠ e)))
  intro i
  change i ≠ outgoing.symm z ↔ (outgoing i).val ≠ z.val
  exact not_congr (outgoing.eq_symm_apply.trans ⟨congrArg Subtype.val, Subtype.ext⟩)

/-- The unique origin used in Corollary 24 is the all-zero edge. -/
def zeroEdge {k : ℕ} (hk : 2 ≤ k) (m : ℕ) : Fin (m+1) → Fin k := fun _ => ⟨0, by omega⟩

/-- The local orders use the `k-1` nonprescribed exits at each vertex. The
root exits by the zero loop first; the final exit at every other vertex is
its tree edge. Reading the resulting circuit from the zero window is an
executable bijection. -/
def basedSequenceCode {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    ((Fin (TreeCoding.budget k m) → Fin k) × ((Fin m → Fin k) → Equiv.Perm (Fin (k-1)))) ≃
      Based (zeroEdge hk m) (k ^ (m+1)) := by
  cases k with
  | zero => omega
  | succ d =>
    let G := deBruijnGraph (Fin (d+1)) m
    let first := zeroEdge hk m
    letI : NeZero ((d+1)^(m+1)) := ⟨pow_ne_zero _ (by omega)⟩
    have bal (v : Fin m → Fin (d+1)) :
        (Finset.univ.filter fun e => G.src e = v).card =
          (Finset.univ.filter fun e => G.dst e = v).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr ((stageOutgoingEquiv v).symm.trans (stageIncomingEquiv v))
    let code := TreeCoding.spanningTreeCode hk m (G.src first)
    exact (((code.prodCongr (Equiv.refl _)).trans (treeOrders G first (letterBasis d m))).trans
      (Best.tourEquiv G first bal (fun v => ⟨(stageOutgoingEquiv v 0).val, (stageOutgoingEquiv v 0).property⟩))).trans
        (tourWordEquiv first (by simp))

/-- Corollary 24, with cyclic words taken modulo rotation. -/
noncomputable def cyclicSequenceCode {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    ((Fin (k^m-m-1) → Fin k) × ((Fin m → Fin k) → Equiv.Perm (Fin (k-1)))) ≃
      Quotient (rotation (Fin k) (k^(m+1)) (m+1)) :=
  (basedSequenceCode hk m).trans (rotationEquiv _).symm

/-- Every binary local order is forced, so only the optimal tree bits remain. -/
noncomputable def binarySequenceCode (m : ℕ) :
    (Fin (2^m-m-1) → Fin 2) ≃ Quotient (rotation (Fin 2) (2^(m+1)) (m+1)) := by
  letI : Unique (Equiv.Perm (Fin 1)) :=
    ⟨⟨Equiv.refl _⟩, fun e => Equiv.ext fun i => Subsingleton.elim _ _⟩
  exact (Equiv.prodUnique _ ((Fin m → Fin 2) → Equiv.Perm (Fin 1))).symm.trans
    (cyclicSequenceCode (k := 2) (by decide) m)

abbrev Input (k m : ℕ) :=
  (Fin (TreeCoding.budget k m) → Fin k) × ((Fin m → Fin k) → Equiv.Perm (Fin (k-1)))

/-- Exact rational probability on the finite sampler input space. -/
noncomputable def probability {k m : ℕ} (event : Input k m → Prop) : ℚ := by
  classical
  exact ((Finset.univ.filter event).card : ℚ) / (Fintype.card (Input k m) : ℚ)

/-- The uniform input law factors into one uniform letter for each input
position and one independent uniform local permutation for each vertex. -/
theorem probability_independent {k m : ℕ}
    (letters : Fin (TreeCoding.budget k m) → Finset (Fin k))
    (orders : (Fin m → Fin k) → Finset (Equiv.Perm (Fin (k-1)))) :
    probability (fun x : Input k m =>
      (∀ i, x.1 i ∈ letters i) ∧ ∀ v, x.2 v ∈ orders v) =
      (∏ i, ((letters i).card : ℚ) / k) *
        ∏ v, ((orders v).card : ℚ) / (Nat.factorial (k-1) : ℕ) := by
  classical
  unfold probability
  calc
    _ = (((Fintype.piFinset letters ×ˢ Fintype.piFinset orders).card : ℚ) /
          (Fintype.card (Input k m) : ℚ)) := by congr 3; ext; simp
    _ = _ := by
      simp [Input, Fintype.card_perm, Finset.prod_div_distrib, Nat.cast_prod,
        Nat.cast_mul, mul_div_mul_comm]

/-- The mass of each rotation class under the Corollary 24 sampler. -/
theorem probability_sequence {k m : ℕ} (hk : 2 ≤ k)
    (s : Quotient (rotation (Fin k) (k^(m+1)) (m+1))) :
    probability (fun x : Input k m => cyclicSequenceCode hk m x = s) =
      1 / ((k : ℚ) ^ (k^m-m-1) * (Nat.factorial (k-1) : ℚ) ^ (k^m)) := by
  classical
  let c := cyclicSequenceCode hk m
  unfold probability
  calc
    _ = (({c.symm s} : Finset (Input k m)).card : ℚ) / (Fintype.card (Input k m) : ℚ) := by
      congr 3
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact c.eq_symm_apply.symm.trans Finset.mem_singleton.symm
    _ = _ := by
      have card : Fintype.card (Input k m) = k ^ (k^m-m-1) * (Nat.factorial (k-1)) ^ (k^m) := by
        unfold Input
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_perm]
        rfl
      have one : ({c.symm s} : Finset (Input k m)).card = 1 :=
        Finset.card_singleton (α := Input k m) _
      rw [one, card]
      push_cast
      rfl

end DeBruijn.SequenceCode
