module

public import DeBruijn.OddRainbow

/-! # The second transversal, Section 4.5

The vertices of the auxiliary cycle alternate between `4j+1` and `4j+8`.
We cut it four times and splice its two long runs in the order specified by
the paper. The index attached to an arc below is the index of the old arc
whose Walecki colour it receives.
-/

@[expose] public section

namespace DeBruijn.Walecki

def alt (t e o i : ℕ) := wrap3 (4*t+2) (2*i + if i%2 = 0 then e else o)

private theorem alt_bound {t e o i : ℕ} (he : e ≤ 4*t+2) (ho : o ≤ 4*t+2)
    (hi : i < 4*t+2) : alt t e o i < 4*t+2 := by
  unfold alt wrap3 cycleWrap
  split_ifs <;> omega

private theorem alt_injective {t e o i j : ℕ} (he : e ≤ 4*t+2) (ho : o ≤ 4*t+2)
    (hpar : e%2 ≠ o%2) (hi : i < 4*t+2) (hj : j < 4*t+2)
    (h : alt t e o i = alt t e o j) : i = j := by
  unfold alt wrap3 cycleWrap at h
  split_ifs at h <;> omega

/-- After infinity, visit old indices `m+1,…,N-1,2,…,m,1,0`. -/
def rIndex (t i : ℕ) :=
  if i < 2*t+1 then (2*t+1)+i else if i < 4*t+1 then i-(2*t+1)+2
  else if i = 4*t+1 then 1 else 0

def rPath (t i : ℕ) :=
  if i = 0 then 4*t+2 else alt t 1 6 (rIndex t i)

def rEdgeIndex (t i : ℕ) :=
  if i = 0 then 4*t+1 else if i = 2*t then 0 else if i = 4*t then 1
  else if i = 4*t+1 then 2*t+1 else rIndex t i

def rColour (t i : ℕ) := alt t (2*t+6) 5 (rEdgeIndex t i)

def rCut (t i : ℕ) :=
  if i = 0 then 4*t+2 else if i = 2*t then 4*t else if i = 4*t then 1
  else if i = 4*t+1 then 6 else if (rIndex t i)%2 = 0 then 4*t-6 else 2

private theorem index_bound (t i : ℕ) : rIndex t i < 4*t+2 := by
  unfold rIndex; split_ifs <;> omega

theorem rPath_le (t i : ℕ) : rPath t i ≤ 4*t+2 := by
  cases t with
  | zero => unfold rPath rIndex alt wrap3 cycleWrap; split_ifs <;> omega
  | succ t =>
    unfold rPath
    split
    · omega
    · exact (alt_bound (by omega) (by omega) (index_bound _ _)).le

theorem rPath_inj {t i j : ℕ} (ht : 2 ≤ t) (hi : i ≤ 4*t+2) (hj : j ≤ 4*t+2)
    (h : rPath t i = rPath t j) : i = j := by
  have hf (s : ℕ) : alt t 1 6 (rIndex t s) < 4*t+2 :=
    alt_bound (by omega) (by omega) (index_bound t s)
  unfold rPath at h
  split_ifs at h with hi' hj' hj'
  · omega
  · have := hf j; omega
  · have := hf i; omega
  · have eq := alt_injective (by omega) (by omega) (by decide : 1%2 ≠ 6%2)
      (index_bound t i) (index_bound t j) h
    unfold rIndex at eq
    split_ifs at eq <;> omega

private theorem edge_bound (t i : ℕ) : rEdgeIndex t i < 4*t+2 := by
  have h := index_bound t i
  unfold rEdgeIndex; split_ifs <;> omega

theorem rColour_lt (t i : ℕ) : rColour t i < 4*t+2 := by
  obtain rfl | rfl | ht : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
  · have small := edge_bound 0 i
    change rEdgeIndex 0 i < 2 at small
    unfold rColour
    generalize hz : rEdgeIndex 0 i = z at *
    obtain rfl | rfl : z = 0 ∨ z = 1 := by omega
    all_goals decide
  · have h := edge_bound 1 i
    unfold rColour alt wrap3 cycleWrap; split_ifs <;> omega
  · exact alt_bound (by omega) (by omega) (edge_bound t i)

theorem rColour_inj {t i j : ℕ} (ht : 2 ≤ t) (hi : i < 4*t+2) (hj : j < 4*t+2)
    (h : rColour t i = rColour t j) : i = j := by
  have eq := alt_injective (by omega : 2*t+6 ≤ 4*t+2) (by omega : 5 ≤ 4*t+2)
    (by omega) (edge_bound t i) (edge_bound t j) h
  unfold rEdgeIndex rIndex at eq
  split_ifs at eq <;> omega

theorem rCut_le {t i : ℕ} (ht : 2 ≤ t) : rCut t i ≤ 4*t+2 := by
  unfold rCut; split_ifs <;> omega

set_option maxHeartbeats 2400000 in
private theorem regular_edge {t j : ℕ} (ht : 2 ≤ t) (hj : j+1 < 4*t+2) :
    let c := alt t (2*t+6) 5 j
    let p := if j%2 = 0 then 4*t-6 else 2
    alt t 1 6 j = cycle (2*t+1) c p ∧
      alt t 1 6 (j+1) = cycle (2*t+1) c (cycleWrap (4*t+3) (p+1)) := by
  dsimp only
  by_cases h : j%2 = 0
  all_goals
    simp only [h, ite_eq_left, ite_false]
    constructor <;> simp (disch := omega) only [alt, cycle, offset, wrap3, cycleWrap, ite_eq_left, ite_eq_right, ↓reduceIte] <;> repeat' (first | omega | split)

set_option maxHeartbeats 4000000 in
theorem rCut_arc {t i : ℕ} (ht : 2 ≤ t) (hi : i < 4*t+2) :
    rPath t i = cycle (2*t+1) (rColour t i) (rCut t i) ∧
    rPath t (i+1) = cycle (2*t+1) (rColour t i) (cycleWrap (4*t+3) (rCut t i + 1)) := by
  by_cases h0 : i = 0
  · subst i
    constructor <;>
      simp (disch := omega) only [rPath, rColour, rCut, rEdgeIndex, rIndex, alt, wrap3, cycle,
        offset, cycleWrap, ite_eq_left, ite_eq_right, ↓reduceIte] <;> omega
  by_cases hm : i = 2*t
  · subst i
    constructor <;>
      simp (disch := omega) only [rPath, rColour, rCut, rEdgeIndex, rIndex, alt, wrap3, cycle,
        offset, cycleWrap, ite_eq_left, ite_eq_right, ↓reduceIte] <;> repeat' (first | omega | split)
  by_cases hn : i = 4*t
  · subst i
    constructor <;>
      simp (disch := omega) only [rPath, rColour, rCut, rEdgeIndex, rIndex, alt, wrap3, cycle,
        offset, cycleWrap, ite_eq_left, ite_eq_right, ↓reduceIte]; omega
  by_cases hl : i = 4*t+1
  · subst i
    constructor <;>
      simp (disch := omega) only [rPath, rColour, rCut, rEdgeIndex, rIndex, alt, wrap3, cycle,
        offset, cycleWrap, ite_eq_left, ite_eq_right, ↓reduceIte] <;> omega
  have hs : rIndex t (i+1) = rIndex t i + 1 := by
    unfold rIndex; split_ifs <;> omega
  have hj : rIndex t i + 1 < 4*t+2 := by
    unfold rIndex; split_ifs <;> omega
  simpa [rPath, rColour, rCut, rEdgeIndex, h0, hm, hn, hl, hs] using regular_edge ht hj

theorem rPath_first (t : ℕ) : rPath t 0 = 4*t+2 := by simp [rPath]

theorem rPath_second {t : ℕ} (ht : 2 ≤ t) : rPath t 1 = 3 := by
  simp (disch := omega) only [rPath, rIndex, alt, wrap3, cycleWrap,
    ite_eq_left, ite_eq_right]
  omega

theorem rPath_last {t : ℕ} (ht : 2 ≤ t) : rPath t (4*t+2) = 1 := by
  simp (disch := omega) only [rPath, rIndex, alt, wrap3, cycleWrap,
    ite_eq_left, ite_eq_right, ↓reduceIte]

theorem rColour_first {t : ℕ} (ht : 2 ≤ t) : rColour t 0 = 3 := by
  simp (disch := omega) only [rColour, rEdgeIndex, alt, wrap3, cycleWrap,
    ite_eq_left, ite_eq_right, ↓reduceIte]
  omega

theorem rColour_cut_one {t : ℕ} (ht : 2 ≤ t) : rColour t (4*t) = 7 := by
  simp (disch := omega) only [rColour, rEdgeIndex, alt, wrap3, cycleWrap,
    ite_eq_left, ite_eq_right, ↓reduceIte]

/-- The only Walecki position used by both transversals is position one:
there `R` leaves vertex six and `Q` leaves zero. Translation preserves positions. -/
theorem r_q_cuts {t i j : ℕ} (ht : 2 ≤ t) (h : rCut t i = qCut t j) :
    i = 4*t ∧ j = 0 := by
  unfold rCut qCut at h
  split_ifs at h <;> omega

def rRainbow (t : ℕ) (ht : 2 ≤ t) : RainbowPath (4*t+3) ℕ where
  cycle := cycle (2*t+1)
  path := rPath t
  colour := rColour t
  cut := rCut t
  path_inj := fun _ hi _ hj h => rPath_inj ht (by omega) (by omega) h
  colour_lt := by intro i _; have := rColour_lt t i; omega
  cut_lt := by intro i hi; have := rCut_le (i := i) ht; omega
  colour_inj := fun _ _ hi hj h => rColour_inj ht (by omega) (by omega) h
  cycle_inj := fun _ hc _ hi _ hj h => cycle_inj (by omega) (by omega) (by omega) h
  arc_inj := by
    intro c d hc hd i hi j hj h h'
    have hk : 2*(2*t+1)+1 = 4*t+3 := by omega
    rw [← hk] at h'
    exact arc_inj (by omega) (by omega) (by omega) (by omega) h h'
  cut_src := fun i hi => (rCut_arc ht (by omega : i < 4*t+2)).1
  cut_dst := fun i hi => (rCut_arc ht (by omega : i < 4*t+2)).2

end DeBruijn.Walecki
