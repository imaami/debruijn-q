module

public import DeBruijn.TreeCost
public import DeBruijn.TreeFastEquiv

/-! # Running the fixed-root sampler through every dimension

At level `j+1`, the input slice and the previous parent table construct the
redirected tree array. The charged run must emit the parent table of the next
tree. The work and storage figures are the pass and slot charges defined in `TreeCost`.
-/

@[expose] public section

namespace DeBruijn.TreeCoding.Tower
open Bidkhori
open Bidkhori.Fast

variable {k j : ℕ}

abbrev Words (k j : ℕ) := Fin j → Fin k
abbrev Graph (k j : ℕ) := deBruijnGraph (Fin k) j

local instance wordOrd : LinearOrder (Words k j) := LinearOrder.lift' wordNumber wordNumber.injective

def numbers : @OrderIso (Words k j) (Fin (k^j)) wordOrd.toLE inferInstance := ⟨wordNumber, Iff.rfl⟩

theorem positive (hk : 2 ≤ k) (r : Words k (j+1)) :
    ∀ v, 0 < ((Graph k j).redirect r).indegree v :=
  ArcGraph.redirect_positive_indegree _ r (fun v => by rw [stage_indegree]; omega)
    (by rw [stage_indegree]; exact hk)

/-- The same splitting of the input word used by `compose`. Its two components
can be viewed as adjacent slices of the original input. -/
def split (hk : 2 ≤ k) (j : ℕ) (w : Fin (budget k (j+1)) → Fin k) :
    (Fin (budget k j) → Fin k) × (Fin (extra k j) → Fin k) :=
  (Fin.appendEquiv _ _).symm ((Equiv.cast (congrArg (fun n => Fin n → Fin k) (budget_succ hk j))) w)

/-- The actual queue input of the specified level of the fixed-root bijection. -/
def inputArray (hk : 2 ≤ k) (r : Words k (j+1)) (prev : (Graph k j).InTree (Fin.init r))
    (part : Fin (extra k j) → Fin k) : ((Graph k j).redirect r).TreeArray :=
  (⟨none, (ArcGraph.redirectTreeEquiv (Graph k j) r) prev⟩,
    (ArcGraph.redirectEntriesEquiv (Graph k j) r).symm (stageEntriesEquiv hk r part))

/-- The output tree of the fixed-root level. -/
def level (hk : 2 ≤ k) (r : Words k (j+1)) (prev : (Graph k j).InTree (Fin.init r))
    (part : Fin (extra k j) → Fin k) : (Graph k (j+1)).InTree r :=
  (stageLineTreeEquiv r).symm
    ((ArcGraph.fixedRootFromLineBijection _ r (treeArrayEquiv _ (positive hk r)))
      (prev, stageEntriesEquiv hk r part))

theorem level_succ (hk : 2 ≤ k) (r : Words k (j+1)) (w : Fin (budget k (j+1)) → Fin k) :
    level hk r (spanningTreeCode hk j (Fin.init r) (split hk j w).1) (split hk j w).2 =
      spanningTreeCode hk (j+1) r w := rfl

theorem line_result (hk : 2 ≤ k) (r : Words k (j+1)) (prev : (Graph k j).InTree (Fin.init r))
    (part : Fin (extra k j) → Fin k) :
    let out := treeArrayEquiv _ (positive hk r) (inputArray hk r prev part)
    (out.1, out.2.parent) = (r, ((stageLineTreeEquiv r) (level hk r prev part)).parent) := by
  simp only [level, Equiv.apply_symm_apply]
  let G := Graph k j
  let H := G.redirect r
  let out := treeArrayEquiv H (positive hk r) (inputArray hk r prev part)
  let lines := ArcGraph.onlyRootEquiv H.LineTree r (fun _ T => ArcGraph.redirect_line_root G r T)
  change (out.1, out.2.parent) = (r, ((ArcGraph.redirectLineEquiv G r).symm (lines out)).parent)
  have any (y : Σ e, H.LineTree e) :
      (y.1,y.2.parent) = (r, ((ArcGraph.redirectLineEquiv G r).symm (lines y)).parent) := by
    obtain ⟨e, T⟩ := y
    obtain rfl := ArcGraph.redirect_line_root G r T
    rfl
  exact any out

/-- A certificate records one actual run and its tree. The traversal/scatter and
the initialization are charged by their numbers of entries as in `stage_resources`. -/
structure LevelRun (hk : 2 ≤ k) (r : Words k (j+1)) (prev : (Graph k j).InTree (Fin.init r))
    (part : Fin (extra k j) → Fin k) (out : (Graph k (j+1)).InTree r) (work space : ℕ) : Prop where
  trace : ∃ log probes,
    let H := (Graph k j).redirect r
    let rows := arrayRows H (inputArray hk r prev part)
    run H numbers redirectNumber rows = some (log,probes) ∧
    runTree H numbers redirectNumber rows = some ((r, ((stageLineTreeEquiv r) out).parent),probes) ∧
    work = stageWork (k^(j+1)) (k^j+1) (rowEntries rows) log.length probes ∧
    space = stageSpace (k^(j+1)) (k^j+1) (rowEntries rows) log.length

theorem level_run (hk : 2 ≤ k) (r : Words k (j+1)) (prev : (Graph k j).InTree (Fin.init r))
    (part : Fin (extra k j) → Fin k) :
    ∃ work space, LevelRun hk r prev part (level hk r prev part) work space ∧
      work ≤ 16*k^(j+1) ∧ space ≤ 17*k^(j+1) := by
  let H := (Graph k j).redirect r
  let a := inputArray hk r prev part
  obtain ⟨ls, n, hs, hw, hspace⟩ := stage_resources numbers redirectNumber (positive hk r) a
  obtain ⟨n',_,ht⟩ := realizes_bijection H (positive hk r) a numbers redirectNumber
  have pair := line_result hk r prev part
  dsimp only at pair
  rw [pair] at ht
  have eq : n = n' := by
    unfold Fast.runTree at ht
    rw [hs] at ht
    cases endRow : ls.getLast? <;> simp [endRow] at ht
    exact ht.2
  subst n'
  exact ⟨_, _, ⟨ls,n,hs,ht,rfl,rfl⟩,hw,hspace⟩

/-- A bottom-up evaluation on one input, including its true intermediate trees and
the measured traversal at each level. One unit per level covers advancing the
root prefix and input offsets. A final pass of length `k^(j+1)` copies the last
letter of each emitted parent into the next digit table. The previous table
remains live until the new table is ready. Work is added and the maximum live storage is retained. -/
inductive Run (hk : 2 ≤ k) : (m : ℕ) → (r : Words k m) → (Fin (budget k m) → Fin k) →
    (Graph k m).InTree r → ℕ → ℕ → Prop where
  | base (r : Words k 0) (w : _) : Run hk 0 r w (baseTree r) 0 0
  | next {j : ℕ} {r : Words k (j+1)} {w : _} {prev out : _} {work peak charge slots : ℕ}
      (prior : Run hk j (Fin.init r) (split hk j w).1 prev work peak)
      (current : LevelRun hk r prev (split hk j w).2 out charge slots) :
      Run hk (j+1) r w out (work+1+charge+k^(j+1)) (max peak (k^j+slots+k^(j+1)))

/-- Implementation-specific prices, uniform in alphabet size, dimension and input.
The setup and register allowances also cover the dimension-zero sampler. -/
structure RAMPrices where
  opsPerVisit : ℕ
  wordsPerSlot : ℕ
  setupOps : ℕ
  fixedWords : ℕ

/-- Per-stage implementation bounds, indexed by the certificates of a particular
tower run. At every level the implementer supplies upper bounds for *all* operations and live
workspace of that level, including its input slice and parent-table accesses.
The digit input, root and prefix bookkeeping have a separate tower-wide allowance.
In particular a repeated whole-table copy on each update cannot in general satisfy
the step premise at a fixed price per visit. The relation is indexed by the actual
level certificates, including the transcript and measured cursor probes. It does
not define a machine instruction semantics or prove backend conformance. -/
inductive Run.RespectsCharges (p : RAMPrices) {k : ℕ} {hk : 2 ≤ k} :
    {m : ℕ} → {r : Words k m} → {w : Fin (budget k m) → Fin k} →
    {t : (Graph k m).InTree r} → {work peak : ℕ} →
    Run hk m r w t work peak → ℕ → ℕ → Prop where
  | base (r : Words k 0) (w : Fin (budget k 0) → Fin k) {ops live : ℕ}
      (setup : ops ≤ p.setupOps) (fixed : live ≤ p.fixedWords) :
      Run.RespectsCharges p (Run.base r w) ops live
  | next {j : ℕ} {r : Words k (j+1)} {w : Fin (budget k (j+1)) → Fin k}
      {prev out : _} {work peak charge slots ops live spent occupied : ℕ}
      {prior : Run hk j (Fin.init r) (split hk j w).1 prev work peak}
      {stage : LevelRun hk r prev (split hk j w).2 out charge slots}
      (earlier : Run.RespectsCharges p prior ops live)
      (time : spent ≤ p.opsPerVisit * (1 + charge + k^(j+1)))
      (memory : occupied ≤ p.fixedWords + p.wordsPerSlot * (k^j + slots + k^(j+1))) :
      Run.RespectsCharges p (Run.next prior stage) (ops + spent) (max live occupied)

/-- Uniform prices transfer the tower's accumulated work and maximum slot charge
to primitive operations and workspace. No particular backend or allocator is
assumed to satisfy the step premises. -/
theorem Run.RespectsCharges.bounds {p : RAMPrices} {hk : 2 ≤ k} {m r w t work peak ops live}
    {run : Run hk m r w t work peak} (h : Run.RespectsCharges p run ops live) :
    ops ≤ p.setupOps + p.opsPerVisit * work ∧
      live ≤ p.fixedWords + p.wordsPerSlot * peak := by
  induction h with
  | base _ _ ht hm => simpa using And.intro ht hm
  | @next j _ _ _ _ work peak charge slots ops live spent occupied _ _ _ ht hm ih =>
    constructor
    · have bound := Nat.add_le_add ih.1 ht
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using bound
    · apply max_le
      · exact ih.2.trans (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (le_max_left peak _)) _)
      · exact hm.trans (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (le_max_right peak _)) _)

private theorem run_budget (hk : 2 ≤ k) (m : ℕ) (r : Words k m) (w : Fin (budget k m) → Fin k) :
    ∃ work peak, Run hk m r w (spanningTreeCode hk m r w) work peak ∧
      work ≤ ∑ j ∈ Finset.range m, 18*k^(j+1) ∧ peak ≤ 19*k^m := by
  induction m with
  | zero => exact ⟨0, 0, Run.base r w, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨work,peak,prior,hw,hp⟩ := ih (Fin.init r) (split hk j w).1
    obtain ⟨charge,slots,stage,ht,hs⟩ := level_run hk r _ (split hk j w).2
    have result := Run.next prior stage
    rw [level_succ] at result
    have mono : k^j ≤ k^(j+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have pos : 0 < k^(j+1) := pow_pos (by omega) _
    refine ⟨_, _, result, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; omega
    · exact max_le (by omega) (by omega)

/-- Every prescribed root and input word produces the tree specified by the bijection.
The storage charge includes the current stage tables, the previous parent table,
the input word, root digits, and up to three prefix/offset words per level,
apart from a fixed number of registers. The
word bound includes the one-past-the-end sentinel `k^(j+1)` at each level. -/
theorem sampling_resources {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (r : Words k m) (w : Fin (budget k m) → Fin k) :
    ∃ work peak, Run hk m r w (spanningTreeCode hk m r w) work peak ∧
      work ≤ 36*k^m ∧ peak + budget k m + 4*m ≤ 23*k^m ∧
      ∀ j < m, ∀ x ≤ k^(j+1), x < k*k^m := by
  obtain ⟨work,peak,run,hw,hp⟩ := run_budget hk m r w
  have total := total_work_le hk 18 m (fun j => 18*k^(j+1)) (fun _ _ => le_rfl)
  have len : m < k^m := (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_left hk m)
  exact ⟨work, peak, run, by omega, by unfold budget; omega,
    fun j hj _ hx => stage_word_bound hk (by omega : j+1 ≤ m) hx⟩

/-- If a parent edge is expanded from its last digit, its entire edge address
still fits: an edge leaving a vertex of dimension `j+1` has `j+2` digits. -/
theorem parent_word_bound {k m j : ℕ} (hk : 2 ≤ k) (hj : j < m) (e : Words k (j+2)) :
    (wordNumber e).val < k*k^m := by
  have h := Nat.pow_le_pow_right (by omega : 0 < k) (by omega : j+2 ≤ m+1)
  rw [pow_succ k m, Nat.mul_comm (k^m) k] at h
  exact (wordNumber e).isLt.trans_le h

/-- The stored counters during the numbered walk, including the consumed-edge
mark, satisfy the stated word-size bound even partway through the last level. -/
theorem counter_word_bound {k m j : ℕ} (hk : 2 ≤ k) (hj : j < m) (r : Words k (j+1))
    {v T S rows a} (hr : Residual ((Graph k j).redirect r) (r := v) T S rows)
    (ha : Rep numbers S rows a) (e : Words k (j+1)) :
    a[(numbers e).val] < k*k^m :=
  stage_word_bound hk (by omega : j+1 ≤ m) (counter_le hr ha e)

end DeBruijn.TreeCoding.Tower
