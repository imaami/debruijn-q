module

public import Std

/-!
# Selecting the least ready edge in the tree-array bijection

Both directions of the Bidkhori–Kishore map remove the least ready edge.
After taking an edge and removing one list entry, at most the edge named by
that entry can become ready. A cursor can therefore keep the only candidate
below its scan position and never scan the same position twice (Section 5).

`select_spec` proves that the executable selector finds the global minimum.
`advance_valid` proves its invariant after taking that edge.
`Trace.probe_bound` bounds the total number of readiness-array reads made
by the scan on any run. The one test for the newly freed edge in `advance`
is additional constant work per step.
-/

@[expose] public section

namespace DeBruijn.TreeArray

/-- Read successive readiness flags, at most `fuel` of them. Return the first
ready index (or the upper bound) and the number of flags actually read. -/
def scan (ready : Nat → Bool) (p : Nat) : Nat → Nat × Nat
  | 0 => (p, 0)
  | fuel + 1 =>
    if ready p then (p, 1) else
      let result := scan ready (p + 1) fuel
      (result.1, result.2 + 1)

private theorem scan_spec (ready : Nat → Bool) (p fuel : Nat) :
    let (f, probes) := scan ready p fuel
    p ≤ f ∧ f ≤ p + fuel ∧ (∀ i, p ≤ i → i < f → ready i = false) ∧
      (f < p + fuel → ready f = true ∧ p + probes = f + 1) := by
  induction fuel generalizing p with
  | zero => simp [scan]; omega
  | succ n ih =>
    cases h : ready p with
    | true => simp [scan, h]; omega
    | false =>
      generalize he : scan ready (p + 1) n = u
      obtain ⟨f, probes⟩ := u
      have hh := ih (p + 1)
      rw [he] at hh
      rcases hh with ⟨hlo, hhi, earlier, ok⟩
      simp only [scan, h, Bool.false_eq_true, ↓reduceIte, he]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro i pi if'
        by_cases hi : i = p
        · simpa [hi] using h
        · exact earlier i (by omega) if'
      · intro hf
        obtain ⟨hf, hc⟩ := ok (by omega)
        exact ⟨hf, by omega⟩

structure Cursor where
  pos : Nat
  pending : Option Nat
deriving Repr

/-- The pending edge, if present, is exactly the set of ready indices below
the high-water mark. -/
structure Valid (M : Nat) (ready : Nat → Bool) (s : Cursor) : Prop where
  bound : s.pos ≤ M
  pending_lt : ∀ i, s.pending = some i → i < s.pos
  earlier : ∀ i, i < s.pos → (ready i = true ↔ s.pending = some i)

theorem valid_start (M : Nat) (ready : Nat → Bool) : Valid M ready ⟨0, none⟩ := by
  constructor <;> simp

structure Selection where
  edge : Nat
  pos : Nat
  probes : Nat
deriving Repr

/-- A pending edge takes no scan. Otherwise scan forward from the high-water
mark. On success, advance the high-water mark just past the returned edge. -/
def select (M : Nat) (ready : Nat → Bool) (s : Cursor) : Selection :=
  match s.pending with
  | some e => ⟨e, s.pos, 0⟩
  | none =>
    let (f, n) := scan ready s.pos (M - s.pos)
    ⟨f, min M (f + 1), n⟩

structure Selected (M : Nat) (ready : Nat → Bool) (s : Cursor) (r : Selection) : Prop where
  edge_lt : r.edge < M
  ready_edge : ready r.edge = true
  least : ∀ i, ready i = true → r.edge ≤ i
  behind : r.edge < r.pos
  bound : r.pos ≤ M
  only : ∀ i, i < r.pos → ready i = true → i = r.edge
  probes_exact : s.pos + r.probes = r.pos

theorem select_spec {M : Nat} {ready : Nat → Bool} {s : Cursor}
    (hs : Valid M ready s) (hex : ∃ e < M, ready e = true) :
    Selected M ready s (select M ready s) := by
  cases hp : s.pending with
  | some e =>
    have lt := hs.pending_lt e hp
    have lone : ∀ i, i < s.pos → ready i = true → i = e := by
      intro i hi h
      simpa [hp] using ((hs.earlier i hi).mp h).symm
    simp only [select, hp]
    refine ⟨(Nat.lt_of_lt_of_le lt hs.bound), (hs.earlier e lt).mpr hp, ?_, lt, hs.bound, lone,
      Nat.add_zero _⟩
    intro i hi
    by_cases h : i < e
    · have := lone i (by omega) hi
      omega
    · exact Nat.le_of_not_gt h
  | none =>
    generalize he : scan ready s.pos (M - s.pos) = u
    obtain ⟨f, probes⟩ := u
    have hh := scan_spec ready s.pos (M - s.pos)
    rw [he] at hh
    rcases hh with ⟨hlo, hhi, earlier, ok⟩
    have none_before : ∀ i, i < f → ready i = false := by
      intro i hi
      by_cases h : i < s.pos
      · cases hb : ready i with
        | false => rfl
        | true => simpa [hp] using (hs.earlier i h).mp hb
      · exact earlier i (by omega) hi
    have hM := hs.bound
    have hf : f < M := by
      obtain ⟨e, hem, her⟩ := hex
      by_cases h : f < M
      · exact h
      · have := none_before e (by omega)
        simp_all
    obtain ⟨hit, cost⟩ := ok (by omega)
    have first : ∀ i, ready i = true → f ≤ i := by
      intro i hi
      by_cases h : i < f
      · have := none_before i h
        simp_all
      · omega
    simp only [select, hp, he, Nat.min_eq_right (by omega : f + 1 ≤ M)]
    refine ⟨hf, hit, first, Nat.lt_succ_self _, (by omega : f + 1 ≤ M), ?_, cost⟩
    intro i hi hb
    have := first i hb
    change i < f + 1 at hi
    change i = f
    omega

/-- Keep the one edge whose readiness may have changed, precisely when it is
ready and is behind the new scan position. -/
def advance (pos : Nat) (ready : Nat → Bool) (g : Nat) : Cursor :=
  ⟨pos, if g < pos ∧ ready g = true then some g else none⟩

theorem advance_valid {M : Nat} {before after : Nat → Bool} {s : Cursor} {r : Selection}
    (hr : Selected M before s r) (g : Nat) (taken : after r.edge = false)
    (newly_ready : ∀ i, before i = false → after i = true → i = g) :
    Valid M after (advance r.pos after g) := by
  have lone : ∀ i, i < r.pos → after i = true → i = g := by
    intro i hi hb
    cases h : before i with
    | false => exact newly_ready i h hb
    | true =>
      rw [hr.only i hi h, taken] at hb
      contradiction
  refine ⟨hr.bound, ?_, ?_⟩
  · intro i hi
    simp only [advance] at hi ⊢
    split at hi
    · obtain rfl := Option.some.inj hi
      exact (by assumption : g < r.pos ∧ after g = true).1
    · contradiction
  · intro i hi
    change i < r.pos at hi
    constructor
    · intro hit
      obtain rfl := lone i hi hit
      simp [advance, hi, hit]
    · intro hp
      simp only [advance] at hp
      split at hp
      · obtain rfl := Option.some.inj hp
        exact (by assumption : g < r.pos ∧ after g = true).2
      · contradiction

/-- A finite trace records the initial and final scan positions and the number
of array probes. Each transition uses the same selector as the algorithm. -/
inductive Trace (M : Nat) : Nat → Nat → Nat → Prop where
  | idle (p : Nat) (h : p ≤ M) : Trace M p p 0
  | step {ready : Nat → Bool} {s : Cursor} {p probes : Nat}
      (hs : Valid M ready s) (hex : ∃ e < M, ready e = true)
      (tail : Trace M (select M ready s).pos p probes) :
      Trace M s.pos p ((select M ready s).probes + probes)

theorem Trace.probe_bound {M start finish probes : Nat} (t : Trace M start finish probes) :
    start + probes = finish ∧ finish ≤ M := by
  induction t with
  | idle p h => exact ⟨rfl, h⟩
  | step hs hex _ ih =>
    have h := (select_spec hs hex).probes_exact
    exact ⟨by omega, ih.2⟩

end DeBruijn.TreeArray
