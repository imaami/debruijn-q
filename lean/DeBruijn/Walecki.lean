module

public import DeBruijn.Rainbow

/-! # The Walecki cycles on `2m` residues and one extra vertex (Lemma 18) -/

@[expose] public section

namespace DeBruijn.Walecki

/-- Index zero is the centre of the zigzag. The last position, `2m`, is infinity. -/
def offset (m p : ℕ) := if p % 2 = 0 then p / 2 else 2*m - (p+1)/2

def cycle (m c p : ℕ) :=
  if p = 2*m then 2*m else cycleWrap (2*m) (c + offset m p)

private theorem offset_lt {m p : ℕ} (hp : p < 2*m) : offset m p < 2*m := by
  unfold offset
  split <;> omega

private theorem offset_inj {m p q : ℕ} (hp : p < 2*m) (hq : q < 2*m)
    (h : offset m p = offset m q) : p = q := by
  unfold offset at h
  split_ifs at h <;> omega

private theorem add_cancel {n c a b : ℕ} (_hc : c < n) (ha : a < n) (hb : b < n)
    (h : cycleWrap n (c+a) = cycleWrap n (c+b)) : a = b := by
  unfold cycleWrap at h
  split_ifs at h <;> omega

private theorem cycle_lt {m c p : ℕ} (hc : c < 2*m) (hp : p < 2*m) :
    cycle m c p < 2*m := by
  have h := offset_lt hp
  rw [cycle, ite_eq_right (by omega)]
  apply cycleWrap_lt
  omega

theorem cycle_le {m c p : ℕ} (hc : c < 2*m) (hp : p ≤ 2*m) : cycle m c p ≤ 2*m := by
  by_cases h : p = 2*m
  · simp [cycle, h]
  · exact (cycle_lt hc (by omega : p < 2*m)).le

private theorem finite_cycle_eq {m c p : ℕ} (hp : p < 2*m) :
    cycle m c p = cycleWrap (2*m) (c + offset m p) := ite_eq_right (by omega)

theorem cycle_inj {m c p q : ℕ} (hc : c < 2*m) (hp : p ≤ 2*m) (hq : q ≤ 2*m)
    (h : cycle m c p = cycle m c q) : p = q := by
  by_cases hp' : p = 2*m
  · by_contra hn
    have hl := cycle_lt hc (by omega : q < 2*m)
    have hInf : cycle m c p = 2*m := by simp [cycle, hp']
    omega
  by_cases hq' : q = 2*m
  · have hl := cycle_lt hc (by omega : p < 2*m)
    have hInf : cycle m c q = 2*m := by simp [cycle, hq']
    omega
  have hpp : p < 2*m := by omega
  have hqq : q < 2*m := by omega
  rw [finite_cycle_eq hpp, finite_cycle_eq hqq] at h
  exact offset_inj hpp hqq (add_cancel hc (offset_lt hpp) (offset_lt hqq) h)

/-- The internal arcs at consecutive positions have signed steps `-1,+2,-3,+4,…`. -/
def step (m p : ℕ) := if p % 2 = 0 then 2*m-(p+1) else p+1

private theorem step_lt {m p : ℕ} (hp : p+1 < 2*m) : step m p < 2*m := by
  unfold step; split <;> omega

private theorem step_inj {m p q : ℕ} (hp : p+1 < 2*m) (hq : q+1 < 2*m)
    (h : step m p = step m q) : p = q := by
  unfold step at h
  split_ifs at h <;> omega

private theorem cycle_step {m c p : ℕ} (hc : c < 2*m) (hp : p+1 < 2*m) :
    cycle m c (p+1) = cycleWrap (2*m) (cycle m c p + step m p) := by
  rw [finite_cycle_eq hp, finite_cycle_eq (by omega : p < 2*m)]
  unfold offset step cycleWrap
  split_ifs <;> omega

private theorem at_pos {m c d p : ℕ} (hc : c < 2*m) (hd : d < 2*m) (hp : p < 2*m)
    (h : cycle m c p = cycle m d p) : c = d := by
  rw [finite_cycle_eq hp, finite_cycle_eq hp, Nat.add_comm c, Nat.add_comm d] at h
  exact add_cancel (offset_lt hp) hc hd h

private theorem is_infinity {m c p : ℕ} (hc : c < 2*m) (hp : p ≤ 2*m) :
    cycle m c p = 2*m ↔ p = 2*m := by
  constructor
  · intro h
    by_contra hn
    have := cycle_lt hc (by omega : p < 2*m)
    omega
  · rintro rfl
    simp [cycle]

theorem arc_inj {m c d p q : ℕ} (hc : c < 2*m) (hd : d < 2*m)
    (hp : p ≤ 2*m) (hq : q ≤ 2*m) (h : cycle m c p = cycle m d q)
    (h' : cycle m c (cycleWrap (2*m+1) (p+1)) = cycle m d (cycleWrap (2*m+1) (q+1))) :
    c = d ∧ p = q := by
  have eqinf : p = 2*m ↔ q = 2*m := by
    rw [← is_infinity hc hp, h, is_infinity hd hq]
  by_cases hpi : p = 2*m
  · have hqi := eqinf.mp hpi
    rw [hpi, hqi] at h'
    have hh : cycleWrap (2*m+1) (2*m+1) = 0 := by simp [cycleWrap]
    rw [hh] at h'
    exact ⟨at_pos hc hd (by omega) h', by omega⟩
  have hp0 : p < 2*m := by omega
  have hq0 : q < 2*m := by omega
  rw [show cycleWrap (2*m+1) (p+1) = p+1 from ite_eq_left (by omega),
    show cycleWrap (2*m+1) (q+1) = q+1 from ite_eq_left (by omega)] at h'
  have eqend : p+1 = 2*m ↔ q+1 = 2*m := by
    rw [← is_infinity hc (by omega : p+1 ≤ 2*m), h', is_infinity hd (by omega : q+1 ≤ 2*m)]
  have he : p = q := by
    by_cases he : p+1 = 2*m
    · omega
    have hp1 : p+1 < 2*m := by omega
    have hq1 : q+1 < 2*m := by omega
    rw [cycle_step hc hp1, cycle_step hd hq1, h] at h'
    exact step_inj hp1 hq1 (add_cancel (cycle_lt hd hq0) (step_lt hp1) (step_lt hq1) h')
  subst q
  exact ⟨at_pos hc hd hp0 h, rfl⟩

end DeBruijn.Walecki
