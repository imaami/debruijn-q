module

public import DeBruijn.TreeNumbering

/-! # Materialized parent letters in base-`k` vertex order -/

@[expose] public section

namespace DeBruijn.TreeCoding.Tower

variable {k j : ℕ}

abbrev DigitTable (k j : ℕ) := Vector (Option (Fin k)) (k ^ j)

/-- The prescribed root is the only entry without a parent letter. -/
def digitsOfTree {r : Fin j → Fin k} (T : (deBruijnGraph (Fin k) j).InTree r) : DigitTable k j :=
  Vector.ofFn fun n => (T.parent (wordNumber.symm n)).map (· (Fin.last j))

/-- Last symbol of an edge, computed from its address. -/
def lastDigit (hk : 0 < k) (n : ℕ) : Fin k := ⟨n % k, Nat.mod_lt _ hk⟩

@[simp] theorem lastDigit_wordNumber (hk : 0 < k) (w : Fin (j+1) → Fin k) :
    lastDigit hk (wordNumber w).val = w (Fin.last j) :=
  Fin.ext (numbered_last w).symm

/-- Copy the final letters of the successor edge addresses into a packed vertex table. -/
def collectDigits (hk : 0 < k) (p : Fin (k^(j+1)) → Option (Fin (k^(j+1)))) :
    DigitTable k (j+1) := Vector.ofFn fun i => (p i).map (fun v => lastDigit hk v.val)

theorem collectDigits_eq (hk : 0 < k) {r : Fin (j+1) → Fin k}
    (T : (deBruijnGraph (Fin k) (j+1)).InTree r)
    (p : Fin (k^(j+1)) → Option (Fin (k^(j+1))))
    (hp : ∀ v, p (wordNumber v) = (((stageLineTreeEquiv r) T).parent v).map wordNumber) :
    collectDigits hk p = digitsOfTree T := by
  apply Vector.ext
  intro i hi
  let n : Fin (k^(j+1)) := ⟨i,hi⟩
  let v := wordNumber.symm n
  have hn : wordNumber v = n := wordNumber.apply_symm_apply n
  have h := hp v
  rw [hn] at h
  simp only [collectDigits, digitsOfTree, Vector.getElem_ofFn]
  change (p n).map _ = (T.parent v).map _
  rw [h]
  change ((T.parent v).map Fin.tail |>.map wordNumber).map _ = _
  cases hv : T.parent v with
  | none => rfl
  | some w =>
    simp only [Option.map_some, lastDigit_wordNumber]
    rfl

end DeBruijn.TreeCoding.Tower
