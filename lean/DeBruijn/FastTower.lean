module

public import DeBruijn.TowerRows
public import DeBruijn.TreeIndexed

/-!
# The numbered fixed-root sampler

`sample` operates on a numeric root, a random-access input word, and tables of
parent letters. The previous stage's table supplies each row's last entry.
Each level runs the least-ready elimination on integer addresses and stores
the new parent letters in vertex order.
-/

@[expose] public section

namespace DeBruijn.TreeCoding.Tower

open Bidkhori

variable {k j : ℕ}

/-- Evaluate one level on edge and vertex addresses, recording the actual scan probes. -/
def numericLevelWithProbes (hk : 2 ≤ k) (root : Fin (k^(j+1))) (prev : DigitTable k j)
    (w : Fin (extra k j) → Fin k) : Option ((Fin (k^(j+1)) × DigitTable k (j+1)) × ℕ) := do
  let ((r, parent), probes) ← Fast.indexedRun (numberedDst (k^j) (Nat.pow_pos (by omega)) root)
    (numericRows hk root prev w)
  return ((r, collectDigits (by omega) parent), probes)

/-- Discard the optional profiling information from the current level. -/
def numericLevel (hk : 2 ≤ k) (root : Fin (k^(j+1))) (prev : DigitTable k j)
    (w : Fin (extra k j) → Fin k) : Option (Fin (k^(j+1)) × DigitTable k (j+1)) :=
  (numericLevelWithProbes hk root prev w).map Prod.fst

/-- The parent address of a root edge is its prefix, dropping the last base-`k` digit. -/
def prefixID (hk : 0 < k) (r : Fin (k^(j+1))) : Fin (k^j) :=
  ⟨r.val / k, (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [pow_succ] using r.isLt)⟩

theorem prefixID_wordNumber (hk : 0 < k) (r : Fin (j+1) → Fin k) :
    prefixID hk (wordNumber r) = wordNumber (Fin.init r) := Fin.ext (numbered_endpoints hk r).1.symm

def samplePrefix (hk : 2 ≤ k) {d : ℕ} (w : Fin d → Fin k) :
    (m : ℕ) → (budget k m ≤ d) → Fin (k ^ m) → Option (Fin (k ^ m) × DigitTable k m)
  | 0, _, root => some (root, Vector.replicate _ none)
  | m+1, bound, root => do
    let offset := budget k m
    have room : offset + extra k m ≤ d := (budget_succ hk m) ▸ bound
    let (_, table) ← samplePrefix hk w m (by omega) (prefixID (by omega) root)
    numericLevel hk root table fun i => w ⟨offset + i.val, by have := i.isLt; omega⟩

/-- Sample the tree at the given root. All stages index the original input word
directly, adding the current stage's starting offset. The output has one parent
letter per vertex and marks the root with `none`. -/
def sample (hk : 2 ≤ k) (m : ℕ) (root : Fin (k ^ m)) (w : Fin (budget k m) → Fin k) :
    Option (Fin (k ^ m) × DigitTable k m) := samplePrefix hk w m le_rfl root

private theorem numericLevel_eq (hk : 2 ≤ k) (r : Fin (j+1) → Fin k)
    (prev : (deBruijnGraph (Fin k) j).InTree (Fin.init r)) (w : Fin (extra k j) → Fin k) :
    numericLevel hk (wordNumber r) (digitsOfTree prev) w =
      some (wordNumber r, digitsOfTree (level hk r prev w)) := by
  let G := deBruijnGraph (Fin k) j
  let H := G.redirect r
  let : LinearOrder (Fin (j+1) → Fin k) := LinearOrder.lift' wordNumber wordNumber.injective
  have pos : ∀v, 0 < H.indegree v := ArcGraph.redirect_positive_indegree G r
    (fun v => by simp [G, stage_indegree]; omega) (by rw [show G.indegree _ = k from stage_indegree _]; exact hk)
  let a := inputArray hk r prev w
  let tree := treeArrayEquiv H pos a
  let dst := numberedDst (k^j) (Nat.pow_pos (show 0 < k by omega)) (wordNumber r)
  have std := Fast.indexed_realizes H pos a numbers redirectNumber dst
    (numberedDst_spec (by omega) r)
  obtain ⟨copies,_,hrun⟩ := std
  have eq := line_result hk r prev w
  change (tree.1, tree.2.parent) = (r, _) at eq
  have hr : tree.1 = r := congrArg Prod.fst eq
  have hp : tree.2.parent = ((stageLineTreeEquiv r) (level hk r prev w)).parent := congrArg Prod.snd eq
  let p := fun i => (tree.2.parent (wordNumber.symm i)).map wordNumber
  change Fast.indexedRun dst _ = some ((wordNumber tree.1, p), copies) at hrun
  have rows : numericRows hk (wordNumber r) (digitsOfTree prev) w =
      Fast.numberedRows numbers redirectNumber (arrayRows H a) := numericRows_eq hk r prev w
  unfold numericLevel numericLevelWithProbes
  rw [rows, hrun]
  apply congrArg some
  apply Prod.ext
  · exact congrArg wordNumber hr
  · apply collectDigits_eq
    intro v
    simp [p, hp]

theorem word_views {a b d n : ℕ} (h : n = a + b) (room : n ≤ d) (w : Fin d → Fin k) :
    (Fin.appendEquiv a b).symm ((Equiv.cast (congrArg (fun t => Fin t → Fin k) h))
        (fun i => w ⟨i.val, i.isLt.trans_le room⟩)) =
      (fun i => w ⟨i.val, by omega⟩, fun i => w ⟨a + i.val, by omega⟩) := by
  subst n
  rfl

private theorem samplePrefix_eq (hk : 2 ≤ k) {d : ℕ} (w : Fin d → Fin k) (m : ℕ)
    (room : budget k m ≤ d) (r : Fin m → Fin k) :
    samplePrefix hk w m room (wordNumber r) =
      some (wordNumber r, digitsOfTree (spanningTreeCode hk m r (fun i => w ⟨i.val, i.isLt.trans_le room⟩))) := by
  induction m with
  | zero =>
    apply congrArg some
    apply congrArg (Prod.mk (wordNumber r))
    apply Vector.ext
    intro i hi
    change _ = (digitsOfTree (baseTree r))[i]
    simp only [digitsOfTree,Vector.getElem_ofFn,baseTree,Option.map_none,Vector.getElem_replicate]
  | succ m ih =>
    rw [samplePrefix, prefixID_wordNumber, ih]
    have hs := level_succ hk r (fun i => w ⟨i.val,i.isLt.trans_le room⟩)
    unfold split at hs
    rw [word_views (budget_succ hk m) room w] at hs
    exact (numericLevel_eq hk r _ _).trans
      (congrArg (fun T => some (wordNumber r, digitsOfTree T)) hs)

/-- The numeric sampler returns the certified root and every parent letter of
the arbitrary-root bijection, for every input word. -/
theorem sample_eq (hk : 2 ≤ k) (m : ℕ) (r : Fin m → Fin k) (w : Fin (budget k m) → Fin k) :
    sample hk m (wordNumber r) w =
      some (wordNumber r, digitsOfTree (spanningTreeCode hk m r w)) :=
  samplePrefix_eq hk w m le_rfl r

end DeBruijn.TreeCoding.Tower
