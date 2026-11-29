module

public import DeBruijn.Blocks

/-!
# Adding a symbol to a chain (Lemma 17)

Index the chain starting with the row that will split. The transversal `T`
ends with the last vertex of this row. Its edge at position `i` occurs
at position `cut (owner i)` in row `owner i > 0`. Every positive row
is hit. The old chain's arc uniqueness implies that these hits are unique.
-/

@[expose] public section

namespace DeBruijn

/-- Renaming symbols injectively preserves all three chain conditions. -/
theorem IsBlockChain.map_injective {k : ℕ} {α β : Type*} {P : ℕ → ℕ → α}
    (hc : IsBlockChain k P) (f : α → β) (hf : Function.Injective f) :
    IsBlockChain k (fun q r => f (P q r)) where
  inj q hq r hr s hs h := hc.inj q hq r hr s hs (hf h)
  link q hq := congrArg f (hc.link q hq)
  arcs q hq q' hq' r s hr hs h h' := hc.arcs q hq q' hq' r s hr hs (hf h) (hf h')

namespace ChainLift

variable {α : Type*} {k : ℕ} {P : ℕ → ℕ → α} {T : ℕ → α}

/-- A transversal with the same endpoint as row zero, hitting one arc of
each of the remaining rows. Only positions strictly inside the paths matter. -/
structure Transversal (k : ℕ) (P : ℕ → ℕ → α) (T : ℕ → α) where
  cut : ℕ → ℕ
  owner : ℕ → ℕ
  injective : ∀ i < k, ∀ j < k, T i = T j → i = j
  endpoint : T (k - 1) = P 0 (k - 1)
  hit : ∀ i, i + 1 < k → 0 < owner i ∧ owner i < k ∧ cut (owner i) + 1 < k ∧
    P (owner i) (cut (owner i)) = T i ∧ P (owner i) (cut (owner i) + 1) = T (i + 1)
  covers : ∀ q, 0 < q → q < k → ∃ i, i + 1 < k ∧ owner i = q

/-- It suffices to find *one* arc of the transversal in each positive row.
The positions so obtained are distinct by arc uniqueness in the old chain;
there are exactly as many such positions as positive rows. -/
noncomputable def Transversal.ofHits (hc : IsBlockChain k P)
    (hinj : ∀ i < k, ∀ j < k, T i = T j → i = j) (hend : T (k-1) = P 0 (k-1))
    (hits : ∀ q, 0 < q → q < k → ∃ i r, i+1 < k ∧ r+1 < k ∧
      P q r = T i ∧ P q (r+1) = T (i+1)) : Transversal k P T := by
  classical
  have hpos (q : Fin (k-1)) := hits (q.val+1) (by omega) (by have := q.isLt; omega)
  choose idx pos hidx hpos hsrc hdst using hpos
  let f : Fin (k-1) → Fin (k-1) := fun q => ⟨idx q, by have := hidx q; omega⟩
  have hf : Function.Injective f := by
    intro q q' heq
    have he : idx q = idx q' := congrArg Fin.val heq
    have hq := q.isLt
    have hq' := q'.isLt
    have h1 := hsrc q
    have h2 := hdst q
    rw [he] at h1 h2
    have h := hc.arcs (q.val+1) (by omega) (q'.val+1) (by omega) (pos q) (pos q')
      (hpos q) (hpos q') (h1.trans (hsrc q').symm) (h2.trans (hdst q').symm)
    exact Fin.ext (by omega)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let cut := fun q => if h : q-1 < k-1 then pos ⟨q-1, h⟩ else 0
  let owner := fun i => if h : i < k-1 then (e.symm ⟨i,h⟩).val+1 else 0
  refine ⟨cut, owner, hinj, hend, ?_, ?_⟩
  · intro i hi
    let j : Fin (k-1) := ⟨i, by omega⟩
    let q := e.symm j
    have hq := q.isLt
    have he : idx q = i := congrArg Fin.val (e.apply_symm_apply j)
    have ho : owner i = q.val+1 := dite_eq_left (by omega)
    have hc' : cut (q.val+1) = pos q := by simp [cut, hq]
    rw [ho, hc']
    exact ⟨by omega, by omega, hpos q, he ▸ hsrc q, he ▸ hdst q⟩
  · intro q hq hq'
    let a : Fin (k-1) := ⟨q-1, by omega⟩
    refine ⟨idx a, hidx a, ?_⟩
    have hj := hidx a
    have he : e.symm (f a) = a := e.symm_apply_apply a
    change (if h : idx a < k-1 then (e.symm ⟨idx a,h⟩).val+1 else 0) = q
    rw [dite_eq_left (by omega)]
    change (e.symm (f a)).val+1 = q
    rw [he]
    dsimp [a]
    omega

/-- The new vertex is `none`, at position `h`; the old vertices keep their order. -/
def insert (p : ℕ → α) (h r : ℕ) : Option α :=
  if r < h then some (p r) else if r = h then none else some (p (r - 1))

private theorem insert_inj {p : ℕ → α} (hp : ∀ i < k, ∀ j < k, p i = p j → i = j)
    {h r s : ℕ} (hh : h ≤ k) (hr : r ≤ k) (hs : s ≤ k)
    (he : insert p h r = insert p h s) : r = s := by
  unfold insert at he
  split at he <;> split at he
  all_goals repeat' split at he
  all_goals first | contradiction | (injection he with e; have := hp _ (by omega) _ (by omega) e; omega) | omega

/-- First put row zero followed by the new symbol, then the new symbol
followed by the transversal, then the other old rows split at their marked edge. -/
def rows (t : Transversal k P T) : ℕ → ℕ → Option α
  | 0 => insert (P 0) k
  | 1 => insert T 0
  | q + 2 => insert (P (q + 1)) (t.cut (q + 1) + 1)

private theorem cut_lt (t : Transversal k P T) {q : ℕ} (hq : 0 < q) (hq' : q < k) :
    t.cut q + 1 < k := by
  obtain ⟨i, hi, he⟩ := t.covers q hq hq'
  exact he ▸ (t.hit i hi).2.2.1

private theorem rows_inj (t : Transversal k P T) (hc : IsBlockChain k P) (hk : 2 ≤ k)
    {q r s : ℕ} (hq : q < k + 1) (hr : r ≤ k) (hs : s ≤ k)
    (he : rows t q r = rows t q s) : r = s := by
  match q with
  | 0 => exact insert_inj (hc.inj 0 (by omega)) (by omega) hr hs he
  | 1 => exact insert_inj t.injective (by omega) hr hs he
  | q + 2 =>
    have hcut := cut_lt t (q := q+1) (by omega) (by omega)
    exact insert_inj (hc.inj (q+1) (by omega)) (by omega) hr hs he

private theorem rows_link (t : Transversal k P T) (hc : IsBlockChain k P) (hk : 2 ≤ k)
    {q : ℕ} (hq : q < k + 1) : rows t ((q + 1) % (k + 1)) 0 = rows t q k := by
  match q with
  | 0 => simp [rows, insert, Nat.mod_eq_of_lt (show 1 < k+1 by omega)]
  | 1 =>
    have h1 := hc.link 0 (by omega)
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    simp [rows, insert, Nat.mod_eq_of_lt (show 2 < k+1 by omega), show k ≠ 0 by omega,
      t.endpoint, h1]
  | q + 2 =>
    have cut := cut_lt t (q := q+1) (by omega) (by omega)
    have h := hc.link (q+1) (by omega)
    by_cases e : q + 2 = k
    · rw [e, Nat.mod_self] at h
      rw [show q + 2 + 1 = k+1 by omega, Nat.mod_self]
      simp [rows, insert, show 0 < k by omega, show ¬ k < t.cut (q+1)+1 by omega,
        show k ≠ t.cut (q+1)+1 by omega, h]
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      rw [Nat.mod_eq_of_lt (by omega)]
      simp [rows, insert, show ¬ k < t.cut (q+1)+1 by omega, show k ≠ t.cut (q+1)+1 by omega, h]

/-- The row that contains an old edge after the lift. Exactly the cuts move into row one. -/
private def oldRow (t : Transversal k P T) (q r : ℕ) :=
  if q = 0 then 0 else if r = t.cut q then 1 else q + 1

/-- Each possible type of lifted arc has a row determined by its endpoints. -/
private inductive Located (t : Transversal k P T) : ℕ → Option α → Option α → Prop
  | old (q r : ℕ) (hq : q < k) (hr : r + 1 < k) :
    Located t (oldRow t q r) (some (P q r)) (some (P q (r + 1)))
  | into (i : ℕ) (hi : i < k) :
    Located t (if i = k - 1 then 0 else t.owner i + 1) (some (T i)) none
  | out (i : ℕ) (hi : i < k) :
    Located t (if i = 0 then 1 else t.owner (i - 1) + 1) none (some (T i))

private theorem Located.unique {t : Transversal k P T} (hc : IsBlockChain k P)
    {q q' : ℕ} {u v : Option α} (a : Located t q u v) (b : Located t q' u v) : q = q' := by
  cases a with
  | old q r hq hr =>
    generalize e : some (P q r) = x at b
    generalize f : some (P q (r+1)) = y at b
    cases b with
    | old q' r' hq' hr' =>
      obtain ⟨rfl, rfl⟩ := hc.arcs q hq q' hq' r r' hr hr' (Option.some.inj e) (Option.some.inj f)
      rfl
    | into => contradiction
    | out => contradiction
  | into i hi =>
    generalize e : some (T i) = x at b
    cases b with
    | into j hj =>
      have := t.injective i hi j hj (Option.some.inj e)
      subst j
      rfl
  | out i hi =>
    generalize e : some (T i) = x at b
    cases b with
    | out j hj =>
      have := t.injective i hi j hj (Option.some.inj e)
      subst j
      rfl

private theorem locate (t : Transversal k P T) (hk : 2 ≤ k) {q r : ℕ}
    (hq : q < k + 1) (hr : r < k) :
    Located t q (rows t q r) (rows t q (r + 1)) := by
  match q with
  | 0 =>
    by_cases e : r+1 = k
    · have h := Located.into (t := t) (k-1) (by omega)
      rw [t.endpoint] at h
      simpa [rows, insert, e, hr, show k - 1 = r by omega] using h
    · simpa [rows, insert, hr, show r+1 < k by omega, oldRow] using
        Located.old (t := t) 0 r (by omega) (by omega)
  | 1 =>
    cases r with
    | zero => simpa [rows, insert] using Located.out (t := t) 0 (by omega)
    | succ r =>
      obtain ⟨ho, ho', hc, h1, h2⟩ := t.hit r (by omega)
      simpa [rows, insert, oldRow, Nat.ne_of_gt ho, h1, h2] using Located.old (t := t)
        (t.owner r) (t.cut (t.owner r)) ho' hc
  | q + 2 =>
    obtain ⟨i, hi, he⟩ := t.covers (q+1) (by omega) (by omega)
    have info := t.hit i hi
    rw [he] at info
    obtain ⟨_, hq', hc, h1, h2⟩ := info
    by_cases before : r < t.cut (q+1)
    · simpa [rows, insert, oldRow, show r ≠ t.cut (q+1) by omega,
        show r < t.cut (q+1)+1 by omega, show r+1 < t.cut (q+1)+1 by omega] using
        Located.old (t := t) (q+1) r hq' (by omega)
    by_cases atCut : r = t.cut (q+1)
    · subst r
      simpa [rows, insert, h1, show i ≠ k-1 by omega, he] using Located.into (t := t) i (by omega)
    by_cases atNew : r = t.cut (q+1)+1
    · subst r
      simpa [rows, insert, h2, he] using Located.out (t := t) (i+1) hi
    · have h := Located.old (t := t) (q+1) (r-1) hq' (by omega)
      simpa [rows, insert, oldRow, atCut, show r-1 ≠ t.cut (q+1) by omega,
        show ¬ r < t.cut (q+1)+1 by omega, atNew, show ¬ r+1 < t.cut (q+1)+1 by omega,
        show r+1 ≠ t.cut (q+1)+1 by omega, show r-1+1 = r by omega] using h

/-- **Lemma 17.** Subdividing the marked arcs with a fresh vertex and splitting the
distinguished row into two at this vertex gives a chain on one more symbol. -/
theorem isBlockChain (t : Transversal k P T) (hc : IsBlockChain k P) (hk : 2 ≤ k) :
    IsBlockChain (k+1) (rows t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq r hr s hs he
    exact rows_inj t hc hk hq (by omega) (by omega) he
  · intro q hq
    simpa using rows_link t hc hk hq
  · intro q hq q' hq' r r' hr hr' h1 h2
    have a := locate t hk (r := r) hq (by omega)
    have b := locate t hk (r := r') hq' (by omega)
    rw [h1, h2] at a
    obtain rfl := a.unique hc b
    exact ⟨rfl, rows_inj t hc hk hq (by omega) (by omega) h1⟩

end ChainLift
end DeBruijn
