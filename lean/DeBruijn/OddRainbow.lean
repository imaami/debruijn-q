module

public import DeBruijn.Walecki

/-! # The rainbow path for alphabets of size `4t+3` (Section 4.4)

In the notation of the paper `m=2t+1` and `N=4t+2`. Reconnect three arcs of the
cycle with alternating steps 5 and −1. The resulting path uses each Walecki colour once.
-/

@[expose] public section

namespace DeBruijn.Walecki

/-- Reduce a number below `3n` in at most two subtractions. -/
def wrap3 (n a : ℕ) := cycleWrap n (if a < 2*n then a else a - 2*n)

/-- With even offset zero these are the vertices `g_i`; with offset `m+3` these are
the colours of the arcs out of those vertices. -/
def alternating (t evenOffset i : ℕ) :=
  wrap3 (4*t+2) (2*i + if i%2 = 0 then evenOffset else 3)

private theorem alt_lt {t e i : ℕ} (_ht : 1 ≤ t) (he : e ≤ 4*t+2) (hi : i < 4*t+2) :
    alternating t e i < 4*t+2 := by
  unfold alternating wrap3 cycleWrap
  split_ifs <;> omega

theorem alternating_mod_two {t e i : ℕ} (he : e%2 = 0) :
    alternating t e i % 2 = i % 2 := by
  unfold alternating wrap3 cycleWrap
  split_ifs <;> omega

private theorem alt_inj {t e i j : ℕ} (ht : 1 ≤ t) (he : e ≤ 4*t+2) (hev : e%2 = 0)
    (hi : i < 4*t+2) (hj : j < 4*t+2) (h : alternating t e i = alternating t e j) : i = j := by
  unfold alternating wrap3 cycleWrap at h
  split_ifs at h <;> omega

/-- In the reordered path, the finite vertices have old indices
`0, m+1, …, 2m-1, 1, …, m`. -/
def qIndex (t i : ℕ) :=
  if i = 0 then 0 else if i < 2*t+1 then (2*t+1)+i else i-(2*t+1)+1

def qPath (t i : ℕ) :=
  if i = 4*t+2 then 4*t+2 else alternating t 0 (qIndex t i)

/-- The new arcs replace cuts 0, m and N-1. Record the old index carrying each new colour. -/
def qEdgeIndex (t i : ℕ) :=
  if i = 0 then 4*t+1 else if i = 2*t then 2*t+1 else if i = 4*t+1 then 0
  else qIndex t i

def qColour (t i : ℕ) := alternating t (2*t+4) (qEdgeIndex t i)

/-- Walecki positions at the three exceptional arcs are 1, 3 and N-1. At ordinary arcs
they are N-6 for step 5 and 0 for step −1. -/
def qCut (t i : ℕ) :=
  if i = 0 then 1 else if i = 2*t then 3 else if i = 4*t+1 then 4*t+1
  else if (qIndex t i)%2 = 0 then 4*t-4 else 0

private theorem index_lt {t i : ℕ} (ht : 1 ≤ t) (hi : i < 4*t+2) : qIndex t i < 4*t+2 := by
  unfold qIndex; split_ifs <;> omega

theorem qPath_le {t i : ℕ} (ht : 1 ≤ t) (hi : i ≤ 4*t+2) : qPath t i ≤ 4*t+2 := by
  unfold qPath
  split
  · omega
  · exact (alt_lt ht (by omega : 0 ≤ 4*t+2) (index_lt ht (by omega))).le

theorem qPath_inj {t i j : ℕ} (ht : 1 ≤ t) (hi : i ≤ 4*t+2) (hj : j ≤ 4*t+2)
    (h : qPath t i = qPath t j) : i = j := by
  have hfin : ∀ s < 4*t+2, alternating t 0 (qIndex t s) < 4*t+2 :=
    fun s hs => alt_lt ht (by omega) (index_lt ht hs)
  unfold qPath at h
  split_ifs at h with hi' hj' hj'
  · omega
  · have := hfin j (by omega); omega
  · have := hfin i (by omega); omega
  · have he := alt_inj ht (by omega) (by decide : 0%2 = 0)
      (index_lt ht (by omega)) (index_lt ht (by omega)) h
    unfold qIndex at he
    split_ifs at he <;> omega

private theorem edgeIndex_lt {t i : ℕ} (ht : 1 ≤ t) (hi : i < 4*t+2) :
    qEdgeIndex t i < 4*t+2 := by
  unfold qEdgeIndex qIndex; split_ifs <;> omega

theorem qColour_lt {t i : ℕ} (ht : 1 ≤ t) (hi : i < 4*t+2) : qColour t i < 4*t+2 :=
  alt_lt ht (by omega) (edgeIndex_lt ht hi)

theorem qColour_inj {t i j : ℕ} (ht : 1 ≤ t) (hi : i < 4*t+2) (hj : j < 4*t+2)
    (h : qColour t i = qColour t j) : i = j := by
  have he := alt_inj ht (by omega : 2*t+4 ≤ 4*t+2) (by omega)
    (edgeIndex_lt ht hi) (edgeIndex_lt ht hj) h
  unfold qEdgeIndex qIndex at he
  split_ifs at he <;> omega

theorem qCut_le {t i : ℕ} (ht : 1 ≤ t) : qCut t i ≤ 4*t+2 := by
  unfold qCut; split_ifs <;> omega

-- Resolve forced branches before splitting the remaining modular reductions.
local macro "wrap_arith" : tactic => `(tactic|
  (repeat' (first | contradiction | omega | simp (config := {failIfUnchanged := true}) (disch := omega) only [ite_eq_left, ite_eq_right] |
    split)) <;> done)

set_option maxHeartbeats 1200000 in
/-- An ordinary edge, before any of the three cuts. -/
private theorem regular {t j : ℕ} (ht : 1 ≤ t) (hj : j+1 < 4*t+2) :
    let c := alternating t (2*t+4) j
    let p := if j%2 = 0 then 4*t-4 else 0
    alternating t 0 j = cycle (2*t+1) c p ∧
    alternating t 0 (j+1) = cycle (2*t+1) c (cycleWrap (4*t+3) (p+1)) := by
  dsimp only
  by_cases h : j%2 = 0
  all_goals
    simp only [h, ite_eq_left, ite_false]
    unfold alternating cycle offset wrap3 cycleWrap
    constructor <;> wrap_arith

-- At the three splices, evaluate the vertex, colour and position separately;
-- this also covers the wrap of colour m+3 to zero at t=1.
local macro "splice_value" : tactic => `(tactic|
  (simp only [qPath, qColour, qCut, qEdgeIndex, qIndex, alternating,
    cycle, offset, wrap3, cycleWrap]) <;> wrap_arith)

theorem qPath_first {t : ℕ} (ht : 1 ≤ t) : qPath t 0 = 0 := by splice_value

theorem qPath_last {t : ℕ} : qPath t (4*t+2) = 4*t+2 := by simp [qPath]

theorem qPath_splice {t : ℕ} (ht : 1 ≤ t) : qPath t (2*t) = 1 := by splice_value

theorem qColour_first {t : ℕ} (ht : 1 ≤ t) : qColour t 0 = 1 := by splice_value

theorem qColour_splice {t : ℕ} (ht : 1 ≤ t) : qColour t (2*t) = 3 := by splice_value

theorem qCut_arc {t i : ℕ} (ht : 1 ≤ t) (hi : i < 4*t+2) :
    qPath t i = cycle (2*t+1) (qColour t i) (qCut t i) ∧
    qPath t (i+1) = cycle (2*t+1) (qColour t i) (cycleWrap (4*t+3) (qCut t i + 1)) := by
  by_cases h0 : i = 0
  · subst i
    rw [show qCut t 0 = 1 by splice_value, qColour_first ht,
      qPath_first ht, show qPath t (0+1) = 2 by splice_value]
    constructor <;> splice_value
  by_cases hm : i = 2*t
  · subst i
    rw [show qCut t (2*t) = 3 by splice_value, qColour_splice ht,
      qPath_splice ht, show qPath t (2*t+1) = 5 by splice_value]
    constructor <;> splice_value
  by_cases hn : i = 4*t+1
  · subst i
    rw [show qCut t (4*t+1) = 4*t+1 by splice_value,
      show qColour t (4*t+1) = cycleWrap (4*t+2) (2*t+4) by splice_value,
      show qPath t (4*t+1) = 3 by splice_value,
      show qPath t (4*t+1+1) = 4*t+2 by splice_value]
    constructor <;> splice_value
  have hs : qIndex t (i+1) = qIndex t i + 1 := by
    unfold qIndex
    split_ifs <;> omega
  have hj : qIndex t i + 1 < 4*t+2 := by
    unfold qIndex
    split_ifs <;> omega
  simpa [qPath, qColour, qCut, qEdgeIndex, h0, hm, hn,
    show i ≠ 4*t+2 by omega, show i+1 ≠ 4*t+2 by omega, hs] using regular ht hj

/-- The path `Q` cuts each Walecki cycle once. -/
def qRainbow (t : ℕ) (ht : 1 ≤ t) : RainbowPath (4*t+3) ℕ where
  cycle := cycle (2*t+1)
  path := qPath t
  colour := qColour t
  cut := qCut t
  path_inj := fun _ hi _ hj h => qPath_inj ht (by omega) (by omega) h
  colour_lt := by intro i hi; have := qColour_lt ht (by omega : i < 4*t+2); omega
  cut_lt := by intro i hi; have := qCut_le (i := i) ht; omega
  colour_inj := fun _ _ hi hj h => qColour_inj ht (by omega) (by omega) h
  cycle_inj := fun _ hc _ hi _ hj h => cycle_inj (by omega) (by omega) (by omega) h
  arc_inj := by
    intro c d hc hd i hi j hj h h'
    have hk : 2*(2*t+1)+1 = 4*t+3 := by omega
    rw [← hk] at h'
    exact arc_inj (by omega) (by omega) (by omega) (by omega) h h'
  cut_src := fun i hi => (qCut_arc ht (by omega : i < 4*t+2)).1
  cut_dst := fun i hi => (qCut_arc ht (by omega : i < 4*t+2)).2

theorem blocks_le (t : ℕ) (ht : 1 ≤ t) {q r : ℕ} (hq : q < 4*t+3) (hr : r < 4*t+3) :
    (qRainbow t ht).blocks q r ≤ 4*t+2 := by
  by_cases hz : q = 0
  · simpa [RainbowPath.blocks, hz, qRainbow] using qPath_le ht (by omega : r ≤ 4*t+2)
  · simp only [RainbowPath.blocks, hz, ite_false, qRainbow]
    let i := 4*t+3-1-q
    have hc := qColour_lt ht (by dsimp [i]; omega : i < 4*t+2)
    have hp := qCut_le (i := i) ht
    have hr' := cycleWrap_lt (by omega : qCut t i + 1 + r < 2*(4*t+3))
    have hh := cycle_le (m := 2*t+1) (by omega : qColour t i < 2*(2*t+1))
      (by omega : cycleWrap (4*t+3) (qCut t i+1+r) ≤ 2*(2*t+1))
    change cycle (2*t+1) (qColour t i) (cycleWrap (4*t+3) (qCut t i+1+r)) ≤ 4*t+2
    omega

/-- A chain on the alphabet `Fin (4t+3)`, for every `t ≥ 1`. -/
theorem exists_block_chain_three_mod_four (t : ℕ) (ht : 1 ≤ t) :
    ∃ P : ℕ → ℕ → Fin (4*t+3), IsBlockChain (4*t+3) P := by
  let w := qRainbow t ht
  let P := fun q r => Fin.ofNat (4*t+3) (w.blocks q r)
  have valP : ∀ q r, q < 4*t+3 → r < 4*t+3 → (P q r).val = w.blocks q r := by
    intro q r hq hr
    exact Nat.mod_eq_of_lt (by have := blocks_le t ht hq hr; dsimp [w]; omega)
  have hw := w.isBlockChain (by omega)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro q hq r hr s hs h
    exact hw.inj q hq r hr s hs ((valP q r hq hr).symm.trans ((congrArg Fin.val h).trans
      (valP q s hq hs)))
  · intro q hq
    apply Fin.ext
    rw [valP _ _ (Nat.mod_lt _ (by omega)) (by omega), valP _ _ hq (by omega), hw.link q hq]
  · intro q hq q' hq' r s hr hs h h'
    apply hw.arcs q hq q' hq' r s hr hs
    · rw [← valP q r hq (by omega), ← valP q' s hq' (by omega), h]
    · rw [← valP q (r+1) hq hr, ← valP q' (s+1) hq' hs, h']

end DeBruijn.Walecki
