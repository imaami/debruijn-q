module

public import DeBruijn.Tour
public import DeBruijn.Graph
public import DeBruijn.TreeStage
public import Mathlib.Data.List.FinRange

/-!
# Based de Bruijn words and rotation classes

The tour whose first edge is the all-zero loop gives the unique rotation whose
first window is zero. We use the first position of each edge window as its
index. This shifts the usual sequence of last-edge labels by the vertex length.
-/

@[expose] public section

namespace DeBruijn.SequenceCode

variable {α : Type*} {N m n : ℕ}

abbrev Word (α : Type*) (N n : ℕ) := {x : CyclicWord α N // x.IsDeBruijn n}

/-- The `n` symbols beginning at position `i`, read around the circle. -/
def window (x : CyclicWord α N) (i : ZMod N) (t : Fin n) := x (i + (t.val : ZMod N))

/-- Pick a starting position by prescribing the first window. The paper uses
the zero word; uniqueness holds with any prescribed window. -/
abbrev Based (a : Fin n → α) (N : ℕ) :=
  {x : Word α N n // window x.val 0 = a}

def rotation (α : Type*) (N n : ℕ) : Setoid (Word α N n) where
  r x y := ∃ p : ZMod N, ∀ i, y.val i = x.val (p + i)
  iseqv := {
    refl x := ⟨0, by simp⟩
    symm := by
      rintro x y ⟨p, hp⟩
      exact ⟨-p, fun i => by simp [hp, ← add_assoc]⟩
    trans := by
      rintro x y z ⟨p, hp⟩ ⟨q, hq⟩
      exact ⟨p + q, fun i => by rw [hq,hp,add_assoc]⟩ }

def shift (x : Word α N n) (p : ZMod N) : Word α N n :=
  ⟨fun i => x.val (p+i), by
    intro w
    obtain ⟨i,hi,hu⟩ := x.property w
    refine ⟨i-p, fun t => ?_, fun z hz => ?_⟩
    · simpa [← add_assoc] using hi t
    · have e := hu (p+z) (fun t => by simpa [add_assoc] using hz t)
      rw [← e]; ring⟩

noncomputable def base (a : Fin n → α) (x : Word α N n) : Based a N :=
  let p := (x.property a).exists.choose
  ⟨shift x p, funext fun t => by
    simpa [window,shift] using (x.property a).exists.choose_spec t⟩

theorem related_base (a : Fin n → α) (x : Word α N n) :
    (rotation α N n).r x (base a x).val := ⟨_, fun _ => rfl⟩

theorem based_unique {a : Fin n → α} (x y : Based a N)
    (h : (rotation α N n).r x.val y.val) : x = y := by
  obtain ⟨p,hp⟩ := h
  have hx : ∀ t : Fin n, x.val.val (0 + (t.val : ZMod N)) = a t := congrFun x.property
  have hy : ∀ t : Fin n, x.val.val (p + (t.val : ZMod N)) = a t := by
    intro t
    simpa [window,hp] using congrFun y.property t
  have zero := (x.val.property a).unique hy hx
  exact Subtype.ext (Subtype.ext (funext fun i => by simp [hp,zero]))

/-- The forward map chooses the unique representative in which the prescribed
window starts at zero. Its inverse sends that representative to its rotation class. -/
noncomputable def rotationEquiv (a : Fin n → α) :
    Quotient (rotation α N n) ≃ Based a N where
  toFun := Quotient.lift (base a) (fun x y h =>
    based_unique _ _ ((rotation α N n).trans ((rotation α N n).symm (related_base a x))
      ((rotation α N n).trans h (related_base a y))))
  invFun x := Quotient.mk _ x.val
  left_inv q := Quotient.inductionOn q fun x =>
    Quotient.sound ((rotation α N n).symm (related_base a x))
  right_inv x := based_unique _ x ((rotation α N n).symm (related_base a x.val))

private theorem window_link (x : CyclicWord α N) (i : ZMod N) :
    Fin.tail (window (n := m+1) x i) = Fin.init (window x (i+1)) := by
  funext s
  change x (i + ((s.val+1 : ℕ) : ZMod N)) = x (i + 1 + (s.val : ZMod N))
  push_cast
  congr 1
  ring

/-- The labels read by the usual walk are shifted back by `m` to align the
first edge with the beginning of the length-`m+1` window. -/
def read (e : ZMod N → (Fin (m+1) → α)) : CyclicWord α N :=
  fun i => e (i-m) (Fin.last m)

theorem window_read (e : ZMod N → (Fin (m+1) → α))
    (he : ∀ i, Fin.tail (e i) = Fin.init (e (i+1))) (i : ZMod N) :
    window (read e) i = e i := by
  funext s
  have h := closed_walk_window e he (i-m) s
  rw [sub_add_cancel] at h
  unfold window read
  rw [h]
  congr 2
  ring

def windows (x : CyclicWord α N) (n : ℕ) : List (Fin n → α) :=
  List.ofFn fun i : Fin N => window x (i.val : ZMod N)

variable [NeZero N]

theorem windows_isTour {a : Fin (m+1) → α} (x : Based a N) :
    Best.IsTour (deBruijnGraph α m) a (windows x.val.val (m+1)) := by
  let w := x.val.val
  have pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hzero := x.property
  change window w 0 = a at hzero
  change Best.IsTour _ _ (windows w _)
  constructor
  · apply List.nodup_ofFn_ofInjective
    intro i j eq
    have h : (i.val : ZMod N) = (j.val : ZMod N) := x.val.property.injective eq
    have := congrArg ZMod.val h
    simpa [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt, Fin.ext_iff] using this
  · intro e
    obtain ⟨i,hi,_⟩ := x.val.property e
    apply List.mem_ofFn.mpr
    exact ⟨⟨i.val,ZMod.val_lt _⟩, by rw [ZMod.natCast_zmod_val]; exact funext hi⟩
  · simp [windows, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using pos :
      0 < (List.ofFn fun i : Fin N => window (n := m+1) w (i.val : ZMod N)).length), hzero]
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    simpa [windows,deBruijnGraph] using window_link (m := m) w (i : ZMod N)
  · intro e he
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [windows]; omega)] at he
    obtain rfl := Option.some.inj he
    have last : ((N-1 : Nat) : ZMod N) + 1 = 0 := by
      simpa using congrArg (fun k : Nat => (k : ZMod N)) (Nat.sub_add_cancel pos : N-1+1=N)
    simpa [windows, last, hzero, deBruijnGraph] using window_link (m := m) w ((N-1 : Nat) : ZMod N)

variable [Fintype α] [DecidableEq α]

omit [NeZero N] in
theorem tourLength {a : Fin (m+1) → α} {l : List (Fin (m+1) → α)}
    (t : Best.IsTour (deBruijnGraph α m) a l) (hN : N = Fintype.card α ^ (m+1)) :
    l.length = N := by
  have h : l.toFinset = Finset.univ := by ext; simp [t.all]
  rw [← List.toFinset_card_of_nodup t.nodup, h, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, hN]

omit [Fintype α] [DecidableEq α] in
theorem tourLink {a : Fin (m+1) → α} {l : List (Fin (m+1) → α)}
    (t : Best.IsTour (deBruijnGraph α m) a l) (hl : l.length = N) :
    ∀ i, Fin.tail (cyc l hl i) = Fin.init (cyc l hl (i+1)) := by
  refine cyc_link (R := fun e f => (deBruijnGraph α m).dst e = (deBruijnGraph α m).src f) l hl t.chain (fun hn => ?_)
  have hhead : l.head hn = a := Option.some.inj ((List.head?_eq_some_head hn).symm.trans t.head)
  rw [hhead]
  exact t.close _ (List.getLast?_eq_some_getLast hn)

/-- Materialize the tour once so that each symbol of the based word can be read by index. -/
def fromTour {a : Fin (m+1) → α} {l : List (Fin (m+1) → α)}
    (t : Best.IsTour (deBruijnGraph α m) a l) (hN : N = Fintype.card α ^ (m+1)) : Based a N := by
  let hl := tourLength t hN
  let indexed := arrayCyc (N := N) l.toArray (by simpa using hl)
  refine ⟨⟨read indexed, ?_⟩, ?_⟩
  · rw [show indexed = cyc l hl from arrayCyc_toArray l hl]
    let e := cyc l hl
    have ht : ∀ i, window (read e) i = e i := window_read e (tourLink t hl)
    intro w
    obtain ⟨p,hp,hpw⟩ := List.getElem_of_mem (t.all w)
    have eq : e (p : ZMod N) = w := (cyc_natCast l hl (hl ▸ hp)).trans hpw
    refine ⟨(p : ZMod N), congrFun ((ht _).trans eq), fun i hi => ?_⟩
    exact cyc_injective l hl t.nodup ((ht i).symm.trans ((funext hi).trans eq.symm))
  · change window (read indexed) 0 = a
    rw [show indexed = cyc l hl from arrayCyc_toArray l hl, window_read _ (tourLink t hl)]
    have hp : 0 < l.length := hl.symm ▸ Nat.pos_of_ne_zero (NeZero.ne N)
    have head := t.head
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp] at head
    exact (by simpa [cyc] using Option.some.inj head)

theorem fromTour_window {a : Fin (m+1) → α} {l : List (Fin (m+1) → α)}
    (t : Best.IsTour (deBruijnGraph α m) a l) (hN : N = Fintype.card α ^ (m+1)) (i : ZMod N) :
    window (fromTour t hN).val.val i = cyc l (tourLength t hN) i := by
  change window (read (arrayCyc (N := N) l.toArray (by simpa using tourLength t hN))) i = _
  rw [arrayCyc_toArray l (tourLength t hN)]
  exact window_read _ (tourLink t _) i

private theorem windows_fromTour (a : Fin (m+1) → α) (hN : N = Fintype.card α ^ (m+1))
    (t : {l // Best.IsTour (deBruijnGraph α m) a l}) :
    (⟨windows (fromTour t.property hN).val.val (m+1), windows_isTour _⟩ : {l // Best.IsTour _ a l}) = t := by
  apply Subtype.ext
  apply List.ext_getElem
  · simpa [windows] using (tourLength t.property hN).symm
  · intro i h₁ h₂
    simp only [windows, List.getElem_ofFn, fromTour_window]
    exact cyc_natCast _ _ (tourLength t.property hN ▸ h₂)

private theorem fromTour_windows (a : Fin (m+1) → α) (hN : N = Fintype.card α ^ (m+1))
    (x : Based a N) : fromTour (windows_isTour x) hN = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have e := congrFun (fromTour_window (windows_isTour x) hN i) (0 : Fin (m+1))
  have hz : cyc (windows x.val.val (m+1)) (tourLength (windows_isTour x) hN) i = window x.val.val i := by
    change (List.ofFn fun j : Fin N => window (n := m+1) x.val.val (j.val : ZMod N))[i.val]'(by simpa using ZMod.val_lt i) = _
    rw [List.getElem_ofFn]
    simp
  rw [hz] at e
  simpa [window] using e

/-- Evaluate the preparation step when the input is supplied. The result type
stays polymorphic here so compiling a function-valued result does not delay
the preparation until the first (or each subsequent) query. -/
@[noinline, nospecialize] def preparedEquiv {A S B : Type*}
    (prepare : A → S) (view : S → B) (back : B → A)
    (left : Function.LeftInverse back (view ∘ prepare))
    (right : Function.RightInverse back (view ∘ prepare)) : A ≃ B :=
  ⟨view ∘ prepare, back, left, right⟩

/-- Read an array of tour edges directly, keeping it in the output word's closure. -/
def wordOfArray {a : Fin (m+1) → α} (hN : N = Fintype.card α ^ (m+1))
    (t : {t : Array (Fin (m+1) → α) // Best.IsTour (deBruijnGraph α m) a t.toList}) :
    Based a N := by
  let w := read (arrayCyc (N := N) t.val (by simpa using tourLength t.property hN))
  have hw : w = (fromTour t.property hN).val.val := by
    change _ = read (arrayCyc (N := N) t.val.toList.toArray (by simpa using tourLength t.property hN))
    simp [w]
  exact ⟨⟨w, hw ▸ (fromTour t.property hN).val.property⟩, by
    change window w 0 = a
    rw [hw]; exact (fromTour t.property hN).property⟩

/-- Circuits beginning with the prescribed edge and de Bruijn words whose first
window is that edge determine one another. The forward map materializes its tour
before producing the word's indexing function. Composing with `(rotationEquiv a).symm`
then sends the based word to its rotation class. -/
def tourWordEquiv (a : Fin (m+1) → α) (hN : N = Fintype.card α ^ (m+1)) :
    {l // Best.IsTour (deBruijnGraph α m) a l} ≃ Based a N := by
  let prepare (t : {l // Best.IsTour (deBruijnGraph α m) a l}) :
      {t : Array _ // Best.IsTour (deBruijnGraph α m) a t.toList} :=
    ⟨t.val.toArray, by simpa using t.property⟩
  let back (x : Based a N) : {l // Best.IsTour (deBruijnGraph α m) a l} :=
    ⟨windows x.val.val (m+1), windows_isTour x⟩
  exact preparedEquiv prepare (wordOfArray hN) back
    (by intro t; exact windows_fromTour a hN t)
    (by intro x; exact fromTour_windows a hN x)

end DeBruijn.SequenceCode
