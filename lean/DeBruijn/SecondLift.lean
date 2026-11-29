module

public import DeBruijn.RainbowLift

/-! # A second lift of a cut-cycle chain (Section 4.5)

The first lift inserts a new symbol into every cut cycle. If a third rainbow
path starts at the common endpoint and its second vertex starts the first
transversal, insert this symbol between its first two vertices. The resulting
path hits both split rows and one edge of every remaining colour except the
colour of its initial edge.
-/

@[expose] public section

namespace DeBruijn
namespace ChainLift

variable {α : Type*} {k : ℕ} {P : ℕ → ℕ → α} {T : ℕ → α}

/-- Reindex the rows of a chain so that any prescribed row can be split. -/
private theorem liftAt (hc : IsBlockChain k P) (hk : 2 ≤ k) {d : ℕ} (hd : d < k)
    (hi : ∀ i < k, ∀ j < k, T i = T j → i = j)
    (he : T (k-1) = P d (k-1))
    (hits : ∀ q < k, q ≠ d → ∃ i r, i+1 < k ∧ r+1 < k ∧
      P q r = T i ∧ P q (r+1) = T (i+1)) :
    ∃ R : ℕ → ℕ → Option α, IsBlockChain (k+1) R := by
  let rot := fun q => cycleWrap k (d+q)
  have hlt (q : ℕ) (hq : q < k) : rot q < k := cycleWrap_lt (by omega)
  have hinj {q s : ℕ} (hq : q < k) (hs : s < k) (e : rot q = rot s) : q = s := by
    dsimp [rot, cycleWrap] at e
    split_ifs at e <;> omega
  have h0 : rot 0 = d := by simp [rot,cycleWrap,hd]
  let S := fun q => P (rot q)
  have hS : IsBlockChain k S := by
    constructor
    · intro q hq
      exact hc.inj _ (hlt q hq)
    · intro q hq
      change P (rot ((q+1)%k)) 0 = P (rot q) (k-1)
      rw [← hc.link (rot q) (hlt q hq)]
      congr 2
      have step (i : ℕ) (hi : i < k) : (i+1)%k = if i+1 < k then i+1 else 0 := by
        by_cases hs : i+1 < k
        · simp [hs,Nat.mod_eq_of_lt hs]
        · have heq : i+1 = k := by omega
          simp [heq]
      rw [step _ hq, step _ (hlt q hq)]
      dsimp [rot,cycleWrap]
      split_ifs <;> omega
    · intro q hq q' hq' r r' hr hr' e f
      obtain ⟨e', f'⟩ := hc.arcs _ (hlt q hq) _ (hlt q' hq') _ _ hr hr' e f
      exact ⟨hinj hq hq' e', f'⟩
  let u : Transversal k S T := Transversal.ofHits hS hi (by simpa [S,h0] using he)
    (by
      intro q hq hq'
      apply hits _ (hlt q hq')
      intro e
      exact (Nat.ne_of_gt hq) (hinj hq' (by omega) (e.trans h0.symm)))
  exact ⟨rows u, isBlockChain u hS hk⟩

private theorem retained {p : ℕ → α} {k r c : ℕ} (hr : r+1 < k) (hne : r ≠ c) :
    ∃ s, s+1 < k+1 ∧ insert p (c+1) s = some (p r) ∧
      insert p (c+1) (s+1) = some (p (r+1)) := by
  by_cases h : r < c
  · exact ⟨r, by omega, by simp [insert, show r < c+1 by omega],
           by simp [insert, show r+1 < c+1 by omega]⟩
  · exact ⟨r+1, by omega, by simp [insert, show ¬ r+1 < c+1 by omega, hne],
             by simp [insert, show ¬ r+1+1 < c+1 by omega, show r+1 ≠ c by omega]⟩

end ChainLift

namespace RainbowPath
open ChainLift

variable {α : Type*} {k : ℕ}

/-- Lift twice using three rainbow paths on the same cycle decomposition. -/
theorem secondLift (w z : RainbowPath k α) {v : ℕ → α}
    (u : Transversal k w.blocks v) (hk : 2 ≤ k) (hc : z.cycle = w.cycle)
    (hwz : ArcDisjoint k w.path z.path) (hvz : ArcDisjoint k v z.path)
    (h0 : w.path (k-1) = z.path 0) (h1 : v 0 = z.path 1)
    {j : ℕ} (hj : j+1 < k) (hcolour : w.colour j = z.colour 0)
    (hend : w.path j = z.path (k-1)) :
    ∃ P : ℕ → ℕ → Option (Option α), IsBlockChain (k+2) P := by
  let X := ChainLift.insert z.path 1
  let d := k-j
  have hd : d < k+1 := by dsimp [d]; omega
  have hi (i : ℕ) (hi : i < k+1) (a : ℕ) (ha : a < k+1) (e : X i = X a) : i = a := by
    dsimp [X,ChainLift.insert] at e
    split_ifs at e <;>
      first | omega |
        (have h := z.path_inj _ (by omega) _ (by omega) (Option.some.inj e); omega)
  have hlast (q : ℕ) (hq : 0 < q) (hq' : q < k) :
      w.blocks q (k-1) = w.path (k-1-q) := by
    let i := k-1-q
    have hc' := w.cut_lt i (by dsimp [i]; omega)
    have e : cycleWrap k (w.cut i+1+(k-1)) = w.cut i := by
      unfold cycleWrap; split <;> omega
    change (if q = 0 then _ else w.cycle (w.colour i) (cycleWrap k (w.cut i+1+(k-1)))) = w.path i
    rw [ite_eq_right (by omega), e, ← w.cut_src i (by dsimp [i]; omega)]
  have hcut (q : ℕ) (hq : 0 < q) (hq' : q < k) : u.cut q + 1 < k := by
    obtain ⟨a,ha,e⟩ := u.covers q hq hq'
    exact e ▸ (u.hit a ha).2.2.1
  apply ChainLift.liftAt (ChainLift.isBlockChain u (w.isBlockChain hk) hk) (by omega) hd hi
  · have ed : d = (k-j-2)+2 := by dsimp [d]; omega
    have eq : k-1-(k-j-2+1) = j := by omega
    have cut := hcut (k-j-2+1) (by omega) (by omega)
    rw [ed]
    simp [X, rows, ChainLift.insert, show ¬ k < 1 by omega, show k ≠ 1 by omega,
      show ¬ k < u.cut (k-j-2+1)+1 by omega, show k ≠ u.cut (k-j-2+1)+1 by omega,
      hlast (k-j-2+1) (by omega) (by omega), eq, hend]
  · intro q hq hne
    match q with
    | 0 =>
      refine ⟨0,k-1,by omega,by omega,?_,?_⟩
      · simp [rows, ChainLift.insert, X, blocks, show k-1 < k by omega, h0]
      · simp [rows, ChainLift.insert, X, show k-1+1 = k by omega]
    | 1 =>
      exact ⟨1,0,by omega,by omega,by simp [rows,ChainLift.insert,X],by simp [rows,ChainLift.insert,X,h1]⟩
    | q+2 =>
      let e := k-1-(q+1)
      have he : e+1 < k := by dsimp [e]; omega
      obtain ⟨i,hi',hcol⟩ := z.colour_surj (w.colour_lt e he)
      have hip : 0 < i := by
        by_contra! h
        have heq : i = 0 := by omega
        have := w.colour_inj e j he hj (hcol.symm.trans (heq ▸ hcolour.symm))
        dsimp [d,e] at *
        omega
      have src := z.cut_src i hi'
      have dst := z.cut_dst i hi'
      rw [hc, hcol] at src dst
      have hne' : z.cut i ≠ w.cut e := by
        intro heq
        rw [heq, ← w.cut_src e he] at src
        rw [heq, ← w.cut_dst e he] at dst
        exact hwz e i he hi' src.symm dst.symm
      obtain ⟨p,hp,src',dst'⟩ := w.remaining_arc (q := q+1) (by omega) (by omega)
        (z.cut_lt i hi') hne'
      have ps : w.blocks (q+1) p = z.path i := src'.trans src.symm
      have pd : w.blocks (q+1) (p+1) = z.path (i+1) := dst'.trans dst.symm
      have hkeep : p ≠ u.cut (q+1) := by
        intro ep
        obtain ⟨a,ha,ea⟩ := u.covers (q+1) (by omega) (by omega)
        obtain ⟨_,_,_,es,ed⟩ := u.hit a ha
        rw [ea, ← ep, ps] at es
        rw [ea, ← ep, pd] at ed
        exact hvz a i ha hi' es.symm ed.symm
      obtain ⟨s,hs,s₀,s₁⟩ := ChainLift.retained (p := w.blocks (q+1)) hp hkeep
      refine ⟨i+1,s,by omega,hs,?_,?_⟩
      · simpa [rows,X,ChainLift.insert,Nat.ne_of_gt hip,ps] using s₀
      · simpa [rows,X,ChainLift.insert,pd] using s₁

end RainbowPath
end DeBruijn
