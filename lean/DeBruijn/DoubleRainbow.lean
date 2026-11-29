module

public import DeBruijn.TranslatedRainbow
public import DeBruijn.SecondRainbow
public import DeBruijn.SecondLift

/-! # The second lift, to orders congruent to one modulo four (Section 4.5) -/

@[expose] public section

namespace DeBruijn.Walecki

/-- At their only common Walecki cut position, Q has colour 1 and R has colour 7. -/
theorem r_disjoint (t : ℕ) (ht : 2 ≤ t) :
    RainbowPath.ArcDisjoint (4*t+3) (qPath t) (rPath t) := by
  apply RainbowPath.disjoint_of_cuts (qRainbow t (by omega)) (rRainbow t ht) rfl
  intro i j _ _ h
  obtain ⟨rfl, rfl⟩ := r_q_cuts ht h.symm
  change qColour t 0 ≠ rColour t (4*t)
  rw [qColour_first (t := t) (by omega), rColour_cut_one ht]
  decide

/-- The translated Q has colour 4 at that same position, still distinct from 7. -/
theorem r_disjoint_translated (t : ℕ) (ht : 2 ≤ t) :
    RainbowPath.ArcDisjoint (4*t+3) (fun i => translate t (qPath t i)) (rPath t) := by
  apply RainbowPath.disjoint_of_cuts (translatedRainbow t ht) (rRainbow t ht) rfl
  intro i j _ _ h
  obtain ⟨rfl, rfl⟩ := r_q_cuts ht h.symm
  change translate t (qColour t 0) ≠ rColour t (4*t)
  rw [qColour_first (t := t) (by omega), rColour_cut_one ht]
  unfold translate cycleWrap
  split_ifs <;> omega

/-- The chain on 2m+3 symbols, for m=2t+1 odd and at least five. -/
theorem exists_block_chain_one_mod_four (t : ℕ) (ht : 2 ≤ t) :
    ∃ P : ℕ → ℕ → Fin (4*t+5), IsBlockChain (4*t+5) P := by
  have hr (i : ℕ) (hi : i < 4*t+3) : rPath t i < 4*t+3 :=
    Nat.lt_succ_of_le (rPath_le ht (by omega))
  let z := (rRainbow t ht).finite hr (waleckiBound t)
  have hw := (r_disjoint t ht).finite (qBound t (by omega)) hr
  have hv := (r_disjoint_translated t ht).finite (translatedBound t ht) hr
  let w := qFinite t (by omega)
  let v := translatedFinite t ht
  have h0 : w.path (4*t+3-1) = z.path 0 := by
    change Fin.ofNat _ (qPath t (4*t+2)) = Fin.ofNat _ (rPath t 0)
    rw [qPath_last (t := t), rPath_first t]
  have h1 : v.path 0 = z.path 1 := by
    change Fin.ofNat _ (translate t (qPath t 0)) = Fin.ofNat _ (rPath t 1)
    rw [qPath_first (t := t) (by omega), rPath_second ht]
    congr 1
    unfold translate cycleWrap
    split_ifs <;> omega
  have hc0 : w.colour (2*t) = z.colour 0 := by
    change qColour t (2*t) = rColour t 0
    rw [qColour_splice (t := t) (by omega), rColour_first ht]
  have hend : w.path (2*t) = z.path (4*t+3-1) := by
    change Fin.ofNat _ (qPath t (2*t)) = Fin.ofNat _ (rPath t (4*t+2))
    rw [qPath_splice (t := t) (by omega), rPath_last ht]
  obtain ⟨P, hc⟩ := RainbowPath.secondLift w z (translatedTransversal t ht)
    (by omega) rfl hw hv h0 h1 (j := 2*t) (by omega) hc0 hend
  let e := (Equiv.optionCongr (finSuccEquiv (4*t+3)).symm).trans (finSuccEquiv (4*t+4)).symm
  exact ⟨_, hc.map_injective e e.injective⟩

end DeBruijn.Walecki
