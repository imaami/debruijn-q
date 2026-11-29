import DeBruijn.Tour
import DeBruijn.Graph
import DeBruijn.TreeStage
import Mathlib.Data.List.FinRange

/-!
# Based de Bruijn words and rotation classes

The tour whose first edge is the all-zero loop gives the unique rotation whose
first window is zero. We use the first position of each edge window as its
index. This shifts the usual sequence of last-edge labels by the vertex length.
-/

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

private def shift (x : Word α N n) (p : ZMod N) : Word α N n :=
  ⟨fun i => x.val (p+i), by
    intro w
    obtain ⟨i,hi,hu⟩ := x.property w
    refine ⟨i-p, fun t => ?_, fun z hz => ?_⟩
    · simpa [← add_assoc] using hi t
    · have e := hu (p+z) (fun t => by simpa [add_assoc] using hz t)
      rw [← e]; ring⟩

private noncomputable def base (a : Fin n → α) (x : Word α N n) : Based a N :=
  let p := (x.property a).exists.choose
  ⟨shift x p, funext fun t => by
    simpa [window,shift] using (x.property a).exists.choose_spec t⟩

private theorem related_base (a : Fin n → α) (x : Word α N n) :
    (rotation α N n).r x (base a x).val := ⟨_, fun _ => rfl⟩

private theorem based_unique {a : Fin n → α} (x y : Based a N)
    (h : (rotation α N n).r x.val y.val) : x = y := by
  obtain ⟨p,hp⟩ := h
  have hx : ∀ t : Fin n, x.val.val (0 + (t.val : ZMod N)) = a t := congrFun x.property
  have hy : ∀ t : Fin n, x.val.val (p + (t.val : ZMod N)) = a t := by
    intro t
    simpa [window,hp] using congrFun y.property t
  have zero := (x.val.property a).unique hy hx
  exact Subtype.ext (Subtype.ext (funext fun i => by simp [hp,zero]))

/-- Taking the prescribed window as origin identifies rotation classes with
based words. In particular, this loses exactly the choice of starting point. -/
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
private def read (e : ZMod N → (Fin (m+1) → α)) : CyclicWord α N :=
  fun i => e (i-m) (Fin.last m)

private theorem window_read (e : ZMod N → (Fin (m+1) → α))
    (he : ∀ i, Fin.tail (e i) = Fin.init (e (i+1))) (i : ZMod N) :
    window (read e) i = e i := by
  funext s
  have h := closed_walk_window e he (i-m) s
  rw [sub_add_cancel] at h
  unfold window read
  rw [h]
  congr 2
  ring

private def windows (x : CyclicWord α N) (n : ℕ) : List (Fin n → α) :=
  List.ofFn fun i : Fin N => window x (i.val : ZMod N)

variable [NeZero N]

private theorem windows_isTour {a : Fin (m+1) → α} (x : Based a N) :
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
private theorem tourLength {a : Fin (m+1) → α} {l : List (Fin (m+1) → α)}
    (t : Best.IsTour (deBruijnGraph α m) a l) (hN : N = Fintype.card α ^ (m+1)) :
    l.length = N := by
  have h : l.toFinset = Finset.univ := by ext; simp [t.all]
  rw [← List.toFinset_card_of_nodup t.nodup, h, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, hN]

omit [Fintype α] [DecidableEq α] in
private theorem tourLink {a : Fin (m+1) → α} {l : List (Fin (m+1) → α)}
    (t : Best.IsTour (deBruijnGraph α m) a l) (hl : l.length = N) :
    ∀ i, Fin.tail (cyc l hl i) = Fin.init (cyc l hl (i+1)) := by
  refine cyc_link (R := fun e f => (deBruijnGraph α m).dst e = (deBruijnGraph α m).src f) l hl t.chain (fun hn => ?_)
  have hhead : l.head hn = a := Option.some.inj ((List.head?_eq_some_head hn).symm.trans t.head)
  rw [hhead]
  exact t.close _ (List.getLast?_eq_some_getLast hn)

private def fromTour {a : Fin (m+1) → α} {l : List (Fin (m+1) → α)}
    (t : Best.IsTour (deBruijnGraph α m) a l) (hN : N = Fintype.card α ^ (m+1)) : Based a N := by
  let hl := tourLength t hN
  let e := cyc l hl
  have ht : ∀ i, window (read e) i = e i := window_read e (tourLink t hl)
  refine ⟨⟨read e, ?_⟩, ?_⟩
  · intro w
    obtain ⟨p,hp,hpw⟩ := List.getElem_of_mem (t.all w)
    have eq : e (p : ZMod N) = w := (cyc_natCast l hl (hl ▸ hp)).trans hpw
    refine ⟨(p : ZMod N), congrFun ((ht _).trans eq), fun i hi => ?_⟩
    exact cyc_injective l hl t.nodup ((ht i).symm.trans ((funext hi).trans eq.symm))
  · rw [ht]
    have hp : 0 < l.length := hl.symm ▸ Nat.pos_of_ne_zero (NeZero.ne N)
    have head := t.head
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp] at head
    exact (by simpa [e,cyc] using Option.some.inj head)

private theorem fromTour_window {a : Fin (m+1) → α} {l : List (Fin (m+1) → α)}
    (t : Best.IsTour (deBruijnGraph α m) a l) (hN : N = Fintype.card α ^ (m+1)) (i : ZMod N) :
    window (fromTour t hN).val.val i = cyc l (tourLength t hN) i :=
  window_read _ (tourLink t _) i

/-- Circuits beginning with the prescribed edge and de Bruijn words whose
first window is this edge determine one another, including their starting
positions. Concatenating with `rotationEquiv` forgets the starting position. -/
def tourWordEquiv (a : Fin (m+1) → α) (hN : N = Fintype.card α ^ (m+1)) :
    {l // Best.IsTour (deBruijnGraph α m) a l} ≃ Based a N where
  toFun t := fromTour t.property hN
  invFun x := ⟨windows x.val.val (m+1), windows_isTour x⟩
  left_inv t := by
    apply Subtype.ext
    apply List.ext_getElem
    · simpa [windows] using (tourLength t.property hN).symm
    · intro i h₁ h₂
      simp only [windows, List.getElem_ofFn, fromTour_window]
      exact cyc_natCast _ _ (tourLength t.property hN ▸ h₂)
  right_inv x := by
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

end DeBruijn.SequenceCode
