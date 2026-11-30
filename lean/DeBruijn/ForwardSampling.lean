module

public import DeBruijn.FastTower
public import DeBruijn.Sampling

/-! # The numbered sampler, its output distribution, and its pass and storage charges

`profile` retains the exact probe count of the numbered kernel at every level
before accounting for its other table passes. It uses the same numeric stage,
prefix addresses and slices of the original input as `sample`.
-/

@[expose] public section

namespace DeBruijn.TreeCoding.Tower

open Bidkhori
open Bidkhori.Fast

variable {k j : ℕ}

/-- Compute charges from stage dimensions and the measured probe count. The
materialized parent digits agree with `sample`. Only probes are instrumented;
the other passes and slots are charged according to `TreeCost`. -/
def profilePrefix (hk : 2 ≤ k) {d : ℕ} (w : Fin d → Fin k) :
    (m : ℕ) → (budget k m ≤ d) → Fin (k^m) →
      Option ((Fin (k^m) × DigitTable k m) × (ℕ × ℕ))
  | 0, _, r => some ((r, Vector.replicate _ none), 0, 0)
  | j+1, bound, r => do
    let offset := budget k j
    have room : offset + extra k j ≤ d := (budget_succ hk j) ▸ bound
    let ((_,old),work,peak) ← profilePrefix hk w j (by omega) (prefixID (by omega) r)
    let (out,reads) ← numericLevelWithProbes hk r old
      (fun i => w ⟨offset+i.val, by have := i.isLt; omega⟩)
    let M := k^(j+1)
    let N := k^j+1
    return (out, work+1+stageWork M N M M reads+M, max peak (k^j+stageSpace M N M M+M))

def profile (hk : 2 ≤ k) (m : ℕ) (r : Fin (k^m)) (w : Fin (budget k m) → Fin k) :=
  profilePrefix hk w m le_rfl r

private theorem LevelRun.numeric {hk : 2 ≤ k} {r : Fin (j+1) → Fin k} {p w t charge slots}
    (run : LevelRun hk r p w t charge slots) :
    ∃ n, numericLevelWithProbes hk (wordNumber r) (digitsOfTree p) w =
      some ((wordNumber r, digitsOfTree t),n) ∧
      charge = stageWork (k^(j+1)) (k^j+1) (k^(j+1)) (k^(j+1)) n ∧
      slots = stageSpace (k^(j+1)) (k^j+1) (k^(j+1)) (k^(j+1)) := by
  let G := deBruijnGraph (Fin k) j
  let H := G.redirect r
  let : LinearOrder (Fin (j+1) → Fin k) := LinearOrder.lift' wordNumber wordNumber.injective
  have hpos := ArcGraph.redirect_positive_indegree G r (fun v => by rw [stage_indegree]; omega)
    (by rw [stage_indegree]; exact hk)
  let a := inputArray hk r p w
  obtain ⟨log,n,hlog,ht,hc,hs⟩ := run.trace
  obtain ⟨h1,h2⟩ := run_shape numbers redirectNumber hpos a hlog
  rw [h1,h2] at hc hs
  refine ⟨n, ?_, hc, hs⟩
  let dst := numberedDst (k^j) (Nat.pow_pos (show 0 < k by omega)) (wordNumber r)
  have he := indexedRun_eq H numbers redirectNumber dst (numberedDst_spec (by omega) r) (arrayRows H a)
  rw [ht] at he
  unfold numericLevelWithProbes
  have rows : numericRows hk (wordNumber r) (digitsOfTree p) w =
      numberedRows numbers redirectNumber (arrayRows H a) := numericRows_eq hk r p w
  rw [rows, he]
  let parent := fun i => (((stageLineTreeEquiv r) t).parent (wordNumber.symm i)).map wordNumber
  have hd : collectDigits (show 0 < k by omega) parent = digitsOfTree t := by
    apply collectDigits_eq
    intro v
    simp [parent]
  change some ((wordNumber r,collectDigits _ parent),n) = _
  rw [hd]

private theorem Run.profile_eq {hk : 2 ≤ k} {m r x t work peak}
    (run : Run hk m r x t work peak) {d} (w : Fin d → Fin k) (room : budget k m ≤ d)
    (view : x = fun i => w ⟨i.val,i.isLt.trans_le room⟩) :
    profilePrefix hk w m room (wordNumber r) = some ((wordNumber r,digitsOfTree t),work,peak) := by
  induction run generalizing d with
  | base r x =>
    have table : Vector.replicate _ none = digitsOfTree (baseTree r) := by
      apply Vector.ext
      intro i hi
      simp [digitsOfTree,baseTree]
    rw [profilePrefix,table]
  | @next j r x prev t work peak charge slots prevRun levelRun ih =>
    obtain ⟨n, hn, hwork, hspace⟩ := levelRun.numeric
    have hs := word_views (budget_succ hk j) room w
    rw [← view] at hs
    change split hk j x = _ at hs
    have old := ih w (by have := budget_succ hk j; omega) (congrArg Prod.fst hs)
    rw [profilePrefix,prefixID_wordNumber,old]
    have view2 : (split hk j x).2 = fun i => w ⟨budget k j+i.val, by
      have := i.isLt; have := budget_succ hk j; omega⟩ := congrArg Prod.snd hs
    rw [view2] at hn
    simp only [bind,Option.bind,hn,pure,hwork,hspace]

/-- **Theorem 3**, with the pass and slot accounting of `TreeCost`. One and the same input produces the
prescribed tree code, the same numbered output in the sampler and profiler, and
the indicated worst-case charges. The uniform distribution and optimal input
length of this code are expressed by `wordProbability_output` and
`fixed_length_lower_bound`. -/
theorem numbered_sampling_resources (hk : 2 ≤ k) (m : ℕ) (r : Fin m → Fin k)
    (w : Fin (budget k m) → Fin k) :
    let tree := spanningTreeCode hk m r w
    let out := (wordNumber r,digitsOfTree tree)
    sample hk m (wordNumber r) w = some out ∧
      ∃ work peak, profile hk m (wordNumber r) w = some (out,work,peak) ∧
        work ≤ 36*k^m ∧ peak + budget k m + 4*m ≤ 23*k^m ∧
        ∀ j < m, ∀ i ≤ k^(j+1), i < k*k^m := by
  exact ⟨sample_eq hk m r w, by
    obtain ⟨work,peak,run,hw,hm,word⟩ := sampling_resources hk m r w
    exact ⟨work,peak,run.profile_eq w le_rfl rfl,hw,hm,word⟩⟩

/-- Transfer the certified charges to an implementation of the same tower run.
For this implication the implementation supplies the per-level operation and
workspace bounds using `Run.RespectsCharges.base` for setup and
`Run.RespectsCharges.next` for each evaluation of a numbered level. The four prices
are independent of `k`, `m`, and the input.
`resident` covers the stored input word, root and prefix bookkeeping.
The bounds on execution are conditional on those implementation facts; only the
charge bounds and output correctness of `numbered_sampling_resources` are unconditional. -/
theorem implementation_resources {p : RAMPrices} {hk : 2 ≤ k} {m r w t work peak ops live}
    {run : Run hk m r w t work peak} (execution : Run.RespectsCharges p run ops live)
    {resident : ℕ} (storage : resident ≤ p.wordsPerSlot * (budget k m + 4*m)) :
    ops ≤ p.setupOps + p.opsPerVisit * (36*k^m) ∧
      live + resident ≤ p.fixedWords + p.wordsPerSlot * (23*k^m) := by
  obtain ⟨_, baseWork, basePeak, result, time, space, _⟩ := numbered_sampling_resources hk m r w
  have actual := run.profile_eq w le_rfl rfl
  have same := congrArg Prod.snd (Option.some.inj (actual.symm.trans result))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain ⟨ht, hs⟩ := execution.bounds
  constructor
  · exact ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ time) _)
  · calc
      _ ≤ (p.fixedWords + p.wordsPerSlot * peak) + p.wordsPerSlot * (budget k m + 4*m) := by
        exact Nat.add_le_add hs storage
      _ = p.fixedWords + p.wordsPerSlot * (peak + budget k m + 4*m) := by
        simp only [Nat.mul_add, Nat.add_assoc]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ space) _

end DeBruijn.TreeCoding.Tower

namespace DeBruijn

open TreeCoding TreeCoding.Tower

/-- **Theorem 3.** For every prescribed root the fixed-length code is a bijection;
the numbered sampler computes its output and its profile satisfies the stated
worst-case bounds on pass and slot charges for every input. Uniform independent letters give uniform trees, and every
surjective fixed-length sampler must read at least this many letters. -/
theorem fixed_root_sampling_linear (k m : ℕ) (hk : 2 ≤ k) (r : Fin m → Fin k) :
    ∃ code : (Fin (k^m-m-1) → Fin k) ≃ (deBruijnGraph (Fin k) m).InTree r,
      (∀ w, let out := (wordNumber r, digitsOfTree (code w))
        sample hk m (wordNumber r) w = some out ∧
          ∃ work peak, profile hk m (wordNumber r) w = some (out,work,peak) ∧
            work ≤ 36*k^m ∧ peak + (k^m-m-1) + 4*m ≤ 23*k^m ∧
            ∀ j < m, ∀ i ≤ k^(j+1), i < k*k^m) ∧
      (∀ t, wordProbability (fun w => code w = t) = 1/(k : ℚ)^(k^m-m-1)) ∧
      ∀ s (draw : (Fin s → Fin k) → (deBruijnGraph (Fin k) m).InTree r),
        Function.Surjective draw → k^m-m-1 ≤ s := by
  let c := spanningTreeCode hk m r
  exact ⟨c, numbered_sampling_resources hk m r, wordProbability_output c,
    fun _ draw onto => fixed_length_lower_bound hk c draw onto⟩

end DeBruijn
