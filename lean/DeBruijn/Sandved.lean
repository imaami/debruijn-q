import DeBruijn.Blocks

/-!
# Sandved's chains of order `4r+2`

Write `h = 2r+1`. Number the two copies of the residues modulo `h` by
`0,…,2h-1`. In the row starting at `a<h`, visit
`a,a+1,a-1,a+2,a-2,…,a+h` modulo `2h`, then increment the
residues in the upper half cyclically within that half. The other `h`
rows exchange the halves. This gives the square in `order2_chain.py`,
up to relabelling. A row ends one residue ahead, in the opposite half.
-/

namespace DeBruijn.Sandved

-- The even and odd columns of a row.  The offset b is 0 or h.
private def evenCol (h a b t : ℤ) : ℤ :=
  if t ≤ a then b + a - t
  else if t = a + 1 then h - b else 2*h - b + a + 1 - t

private def oddCol (h a b t : ℤ) : ℤ :=
  if a+t+1 < h then b + a+t+1
  else if a+t+2 = 2*h then h-b else a+t+2-b

private def col (h a b : ℤ) (i : ℕ) : ℤ :=
  if i % 2 = 0 then evenCol h a b (i/2 : ℕ)
  else oddCol h a b (i/2 : ℕ)

private theorem col_bounds {h a b : ℤ} {i : ℕ} (ha : 0 ≤ a) (ha' : a < h)
    (hb : b = 0 ∨ b = h) (hi : (i : ℤ) < 2*h) :
    0 ≤ col h a b i ∧ col h a b i < 2*h := by
  unfold col evenCol oddCol
  rcases hb with rfl | rfl <;> split <;> split <;> (try split) <;> omega

private theorem col_inj {h a b : ℤ} {i j : ℕ} (ha : 0 ≤ a) (ha' : a < h)
    (hb : b = 0 ∨ b = h) (hi : (i : ℤ) < 2*h) (hj : (j : ℤ) < 2*h)
    (he : col h a b i = col h a b j) : i = j := by
  unfold col evenCol oddCol at he
  rcases hb with rfl | rfl <;>
    omega

-- The adjacent columns of a row start at even and odd positions in turn.
private def edge (h a b t : ℤ) (odd : Bool) : ℤ × ℤ :=
  if odd then (oddCol h a b t, evenCol h a b (t+1))
  else (evenCol h a b t, oddCol h a b t)

private theorem edge_columns (h a b : ℤ) (i : ℕ) :
    (col h a b i, col h a b (i+1)) = edge h a b (i/2 : ℕ) (i%2 == 1) := by
  unfold col edge
  by_cases hi : i%2 = 1
  · have h' : (i+1)%2 = 0 := by omega
    have hd : (i+1)/2 = i/2+1 := by omega
    simp [hi, h', hd]
  · have h' : (i+1)%2 = 1 := by omega
    have h : i%2 = 0 := by omega
    have hd : (i+1)/2 = i/2 := by omega
    simp [h, h', hd]

-- Sandved's arc condition, expressed entirely in bounded linear arithmetic.
set_option maxHeartbeats 12000000 in
private theorem edge_inj {r h a a' b b' t t' : ℤ} {o o' : Bool}
    (hh : h = 2*r+1) (ha : 0 ≤ a) (hA : a < h) (ha' : 0 ≤ a') (hA' : a' < h)
    (hb : b = 0 ∨ b = h) (hb' : b' = 0 ∨ b' = h)
    (ht : 0 ≤ t) (hT : t + (if o then 1 else 0) < h)
    (ht' : 0 ≤ t') (hT' : t' + (if o' then 1 else 0) < h)
    (he : edge h a b t o = edge h a' b' t' o') :
    a = a' ∧ b = b' ∧ t = t' ∧ o = o' := by
  cases o <;> cases o' <;> rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    simp only [edge, Bool.false_eq_true, ↓reduceIte, Bool.true_eq, Prod.mk.injEq,
      evenCol, oddCol, and_true, true_and] at * <;> rcases he with ⟨ex, ey⟩ <;>
    omega

-- The rows are read by increasing initial residue, alternating the copies.
private def start (h : ℤ) (q : ℕ) : ℤ := if (q : ℤ) < h then q else (q : ℤ)-h
private def offset (h : ℤ) (q : ℕ) : ℤ := if q%2 = 0 then 0 else h

private theorem start_bounds {h : ℤ} {q : ℕ} (hq : (q : ℤ) < 2*h) :
    0 ≤ start h q ∧ start h q < h := by unfold start; split <;> omega

private theorem offset_cases (h : ℤ) (q : ℕ) : offset h q = 0 ∨ offset h q = h := by
  unfold offset; split <;> simp

private def symbol (r q i : ℕ) : ℤ :=
  col (2*(r : ℤ)+1) (start (2*(r : ℤ)+1) q) (offset (2*(r : ℤ)+1) q) i

/-- Sandved's row `q`, column `i`, with both indices starting at zero. -/
def block (r q i : ℕ) : Fin (4*r+2) :=
  ⟨(symbol r q i).toNat % (4*r+2), Nat.mod_lt _ (by omega)⟩

private theorem val_block {r q i : ℕ} (hq : q < 4*r+2) (hi : i < 4*r+2) :
    ((block r q i).val : ℤ) = symbol r q i := by
  have hs := start_bounds (show (q : ℤ) < 2*(2*(r : ℤ)+1) by omega)
  have hc : 0 ≤ symbol r q i ∧ symbol r q i < 2*(2*(r : ℤ)+1) :=
    col_bounds hs.1 hs.2 (offset_cases _ _) (by omega)
  change (((symbol r q i).toNat % (4*r+2) : ℕ) : ℤ) = _
  rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg hc.1]

private theorem eq_symbol {r q q' i j : ℕ} (hq : q < 4*r+2) (hq' : q' < 4*r+2)
    (hi : i < 4*r+2) (hj : j < 4*r+2) (he : block r q i = block r q' j) :
    symbol r q i = symbol r q' j := by
  rw [← val_block hq hi, ← val_block hq' hj, he]

private theorem first_col (h a b : ℤ) (ha : 0 ≤ a) : col h a b 0 = b+a := by
  simp [col, evenCol, ha]

private theorem last_col {r : ℕ} {a b : ℤ} (ha : 0 ≤ a) (ha' : a < 2*(r : ℤ)+1) :
    col (2*(r : ℤ)+1) a b (4*r+2-1) =
      (2*(r : ℤ)+1-b) + (if a+1 = 2*(r : ℤ)+1 then 0 else a+1) := by
  unfold col evenCol oddCol
  omega

/-- Sandved's square, ordered by successive endpoints, is a chain for every `4*r+2`. -/
theorem isBlockChain (r : ℕ) : IsBlockChain (4*r+2) (block r) := by
  let h : ℤ := 2*(r : ℤ)+1
  have hh : h = 2*(r : ℤ)+1 := rfl
  have hs (q : ℕ) (hq : q < 4*r+2) : 0 ≤ start h q ∧ start h q < h :=
    start_bounds (by omega)
  constructor
  · intro q hq i hi j hj eq
    exact col_inj (hs q hq).1 (hs q hq).2 (offset_cases h q) (by omega) (by omega)
      (eq_symbol hq hq hi hj eq)
  · intro q hq
    have hq' : (q+1)%(4*r+2) < 4*r+2 := Nat.mod_lt _ (by omega)
    apply Fin.ext
    apply (Int.natCast_inj).mp
    rw [val_block hq' (by omega), val_block hq (by omega)]
    change col h _ _ 0 = col h _ _ (4*r+2-1)
    rw [first_col _ _ _ (hs _ hq').1, last_col (hs q hq).1 (hs q hq).2]
    have wrap : (q+1)%(4*r+2) = if q+1 < 4*r+2 then q+1 else 0 := by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · have : q+1 = 4*r+2 := by omega
        simp [this]
    rw [wrap]
    by_cases hw : q+1 < 4*r+2 <;> simp only [hw, ↓reduceIte] <;> unfold offset start <;> omega
  · intro q hq q' hq' i j hi hj e₀ e₁
    have he : edge h (start h q) (offset h q) (i/2 : ℕ) (i%2 == 1) =
        edge h (start h q') (offset h q') (j/2 : ℕ) (j%2 == 1) := by
      rw [← edge_columns, ← edge_columns]
      exact Prod.ext (eq_symbol hq hq' (by omega) (by omega) e₀)
        (eq_symbol hq hq' hi hj e₁)
    obtain ⟨eA, eB, eT, eO⟩ := edge_inj hh (hs q hq).1 (hs q hq).2
      (hs q' hq').1 (hs q' hq').2 (offset_cases _ _) (offset_cases _ _) (by omega)
      (by split <;> simp_all <;> omega) (by omega) (by split <;> simp_all <;> omega) he
    constructor
    · unfold start at eA
      unfold offset at eB
      omega
    · by_cases h : i%2 = 1 <;> by_cases h' : j%2 = 1 <;> simp [h,h'] at eO <;> omega

end DeBruijn.Sandved
