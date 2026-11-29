module

public import DeBruijn.OddRainbow
public import DeBruijn.RainbowLift

/-! # The first lift, to orders divisible by four (Section 4.5) -/

@[expose] public section

namespace DeBruijn.Walecki

/-- Translate ordinary residues by three and fix the symbol for infinity. -/
def translate (t x : ℕ) : ℕ :=
  if x = 4*t+2 then x else cycleWrap (4*t+2) (x+3)

theorem translate_le {t x : ℕ} (ht : 2 ≤ t) (hx : x ≤ 4*t+2) : translate t x ≤ 4*t+2 := by
  unfold translate cycleWrap
  split_ifs <;> omega

theorem translate_inj {t x y : ℕ} (ht : 2 ≤ t) (hx : x ≤ 4*t+2)
    (hy : y ≤ 4*t+2) (h : translate t x = translate t y) : x = y := by
  unfold translate cycleWrap at h
  split_ifs at h <;> omega

theorem translate_cycle {t c p : ℕ} (ht : 2 ≤ t) (hc : c < 4*t+2)
    (hp : p ≤ 4*t+2) :
    translate t (cycle (2*t+1) c p) = cycle (2*t+1) (translate t c) p := by
  have ho : p < 4*t+2 → offset (2*t+1) p < 4*t+2 := by
    intro h
    unfold offset
    split <;> omega
  unfold cycle translate cycleWrap
  split_ifs <;> omega

/-- Translating Q translates the colour of each cut and preserves its position in the cycle. -/
def translatedRainbow (t : ℕ) (ht : 2 ≤ t) : RainbowPath (4*t+3) ℕ := by
  let w := qRainbow t (by omega)
  refine { w with
    path := fun i => translate t (qPath t i)
    colour := fun i => translate t (qColour t i)
    path_inj := ?_, colour_lt := ?_, colour_inj := ?_, cut_src := ?_, cut_dst := ?_ }
  · intro i hi j hj he
    exact qPath_inj (by omega) (by omega) (by omega) (translate_inj ht
      (qPath_le (by omega) (by omega)) (qPath_le (by omega) (by omega)) he)
  · intro i hi
    have h := qColour_lt (t := t) (i := i) (by omega) (by omega)
    unfold translate cycleWrap
    split_ifs <;> omega
  · intro i j hi hj he
    exact qColour_inj (by omega) (by omega) (by omega) (translate_inj ht
      (qColour_lt (by omega) (by omega)).le (qColour_lt (by omega) (by omega)).le he)
  · intro i hi
    have hh := qCut_arc (t := t) (i := i) (by omega) (by omega)
    rw [hh.1, translate_cycle ht (qColour_lt (by omega) (by omega)) (qCut_le (by omega))]
    rfl
  · intro i hi
    have hh := qCut_arc (t := t) (i := i) (by omega) (by omega)
    have hp := qCut_le (t := t) (i := i) (by omega)
    have hp' := cycleWrap_lt (k := 4*t+3) (i := qCut t i+1) (by omega)
    rw [hh.2, translate_cycle ht (qColour_lt (by omega) (by omega)) (by omega)]
    rfl

/-- Equal cut positions in Q have colours of the same parity. The exceptional cuts at
positions 1, 3 and N-1 are distinct from each other and from the two ordinary positions. -/
private theorem common_cut_parity {t i j : ℕ} (ht : 2 ≤ t)
    (h : qCut t i = qCut t j) : qColour t i % 2 = qColour t j % 2 := by
  unfold qCut at h
  unfold qColour
  rw [alternating_mod_two, alternating_mod_two]
  all_goals try omega
  unfold qEdgeIndex
  split_ifs at * <;> omega

theorem translated_disjoint (t : ℕ) (ht : 2 ≤ t) :
    RainbowPath.ArcDisjoint (4*t+3) (qPath t) (fun i => translate t (qPath t i)) := by
  apply RainbowPath.disjoint_of_cuts (qRainbow t (by omega)) (translatedRainbow t ht) rfl
  intro i j hi hj hp he
  change qCut t i = qCut t j at hp
  change qColour t i = translate t (qColour t j) at he
  have hpar := common_cut_parity ht hp
  have hc := qColour_lt (t := t) (i := j) (by omega) (by omega)
  unfold translate cycleWrap at he
  split_ifs at he <;> omega

theorem waleckiBound (t : ℕ) : ∀ c, c+1 < 4*t+3 → ∀ p < 4*t+3, cycle (2*t+1) c p < 4*t+3 := by
  intro c hc p hp
  have := cycle_le (by omega : c < 2*(2*t+1)) (by omega : p ≤ 2*(2*t+1))
  omega

theorem qBound (t : ℕ) (ht : 1 ≤ t) : ∀ i < 4*t+3, qPath t i < 4*t+3 := by
  intro i hi
  exact Nat.lt_succ_of_le (qPath_le ht (by omega))

theorem translatedBound (t : ℕ) (ht : 2 ≤ t) :
    ∀ i < 4*t+3, translate t (qPath t i) < 4*t+3 := by
  intro i hi
  exact Nat.lt_succ_of_le (translate_le ht (qPath_le (by omega) (by omega)))

def qFinite (t : ℕ) (ht : 1 ≤ t) :=
  (qRainbow t ht).finite (qBound t ht) (waleckiBound t)

def translatedFinite (t : ℕ) (ht : 2 ≤ t) :=
  (translatedRainbow t ht).finite (translatedBound t ht) (waleckiBound t)

noncomputable def translatedTransversal (t : ℕ) (ht : 2 ≤ t) :
    ChainLift.Transversal (4*t+3) (qFinite t (by omega)).blocks (translatedFinite t ht).path := by
  apply RainbowPath.transversal (qFinite t (by omega)) (translatedFinite t ht) (by omega) rfl
  · exact (translated_disjoint t ht).finite (qBound t (by omega)) (translatedBound t ht)
  · change Fin.ofNat _ (translate t (qPath t (4*t+3-1))) = Fin.ofNat _ (qPath t (4*t+3-1))
    simp [qPath, translate]

/-- The chain on 2m+2 symbols, where m=2t+1 is odd and at least five. -/
theorem firstLift (t : ℕ) (ht : 2 ≤ t) :
    IsBlockChain (4*t+4) (ChainLift.rows (translatedTransversal t ht)) :=
  ChainLift.isBlockChain _ ((qFinite t (by omega)).isBlockChain (by omega)) (by omega)

theorem exists_block_chain_zero_mod_four (t : ℕ) (ht : 2 ≤ t) :
    ∃ P : ℕ → ℕ → Fin (4*t+4), IsBlockChain (4*t+4) P :=
  ⟨_, (firstLift t ht).map_injective (finSuccEquiv _).symm (finSuccEquiv _).symm.injective⟩

end DeBruijn.Walecki
