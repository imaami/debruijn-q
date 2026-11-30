module

public import DeBruijn.TreeFast
public import DeBruijn.TreeArrayRows

/-! # Pass counts and logical storage charges for one tree-array stage

The executable returns its cursor probe count. Valid inputs determine the
lengths of the two row enumerations, the histogram input and the output
transcript. `run_pass_lengths` links those lengths to the successful run.

`stageWork` charges visits in the named passes. `stageSpace` budgets logical
slots for specified tables and list spines. Turning these charges into bounds
on word operations or live memory requires an implementation with bounded
cost per visit and bounded physical storage per logical slot. In particular,
one needs constant-time indexed access, in-place table updates, constant-time
bounded-word arithmetic, and reclamation of obsolete states. Lean's reference
counter, allocator, compiler and source-level evaluation costs are outside these
definitions. -/

@[expose] public section

namespace DeBruijn.Bidkhori.Fast

variable {V E : Type*} [Fintype V] [DecidableEq V] [LinearOrder E] [Fintype E]
variable {M N : ℕ} {G : ArcGraph V E}

/-- Visits charged to one stage. Two edge vectors are initialized. A row-head
vector is built, the row list for the histogram is built, and that list is
folded. For each of two row materializations, reserve one visit per cell to
construct the free entries and one to append the terminal entry. The histogram
then visits each cell once. The five transcript passes cover taking edges,
reversing the accumulated transcript, finding its last entry, reversing for
first-occurrence lookup, and scattering parents. `probes` is returned by the
cursor. Each visit can require several primitive word operations. -/
def stageWork (edges vertices cells steps probes : ℕ) : ℕ :=
  2*edges + 3*vertices + 5*cells + 5*steps + probes

/-- Logical workspace budget, apart from fixed registers. Reserve two edge
vectors, a vector of row heads and a list of row heads with two slots per
node. The six slots per input cell allow three list spines, including a
temporary spine during row construction. The six slots per transcript entry
allow two list spines sharing their key/value pairs during reversal.
These charges assume compact edge options and addressable, reusable storage. -/
def stageSpace (edges vertices cells steps : ℕ) : ℕ :=
  2*edges + 3*vertices + 6*cells + 6*steps

/-- A successful initialized traversal visits one edge and consumes one cell for
every edge of the graph. These equalities justify charging the numbered run
by its vector capacity. -/
theorem run_shape (ec : E ≃o Fin M) (vc : V ≃ Fin N)
    (positive : ∀ v, 0 < G.indegree v) (a : G.TreeArray) {log probes}
    (h : run G ec vc (arrayRows G a) = some (log, probes)) :
    rowEntries (arrayRows G a) = M ∧ log.length = M := by
  have hr := arrayRows_valid positive a
  have hM : (Finset.univ : Finset E).card = M := by simpa using Fintype.card_congr ec.toEquiv
  obtain ⟨ls,tr,_,_⟩ := hr.decode
  obtain ⟨n,_,he⟩ := run_eq ec vc tr
  rw [h] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
  obtain ⟨keys,nodup⟩ := tr.edges
  exact ⟨(residual_entries hr).trans hM,
    by simpa [keys, hM] using (List.toFinset_card_of_nodup nodup).symm⟩

/-- Sizes of the actual row enumerations and transcript on an initialized
run. The histogram and each materialization cover the same `M` cells; either
direction of traversal of the returned log covers `M` entries. -/
theorem run_pass_lengths (ec : E ≃o Fin M) (vc : V ≃ Fin N)
    (positive : ∀ v, 0 < G.indegree v) (a : G.TreeArray) {log probes}
    (ok : run G ec vc (arrayRows G a) = some (log, probes)) :
    let rows := arrayRows G a
    let heads := List.ofFn fun i => rows (vc.symm i)
    heads.length = N ∧ (heads.map List.length).sum = M ∧
      (Vector.ofFn fun i => rows (vc.symm i)).toList = heads ∧
      log.length = M ∧ log.reverse.length = M ∧ probes ≤ M := by
  obtain ⟨ls, tr, _, _⟩ := (arrayRows_valid positive a).decode
  obtain ⟨n,hn,he⟩ := run_eq ec vc tr
  rw [ok] at he
  have hp : probes = n := congrArg Prod.snd (Option.some.inj he)
  have hl := (run_shape ec vc positive a ok).2
  exact ⟨List.length_ofFn, initialize_visits ec vc (arrayRows_valid positive a),
    Vector.toList_ofFn, hl, by simpa using hl, hp.symm ▸ hn⟩

/-- The work and space bounds concern the transcript actually returned by
`Fast.run`. Its length, the initialized cell count, and the scan work come
from the decoded tree array. The two constants are independent of both
graph dimensions. -/
theorem stage_resources (ec : E ≃o Fin M) (vc : V ≃ Fin N)
    (positive : ∀ v, 0 < G.indegree v) (a : G.TreeArray) :
    ∃ log probes, run G ec vc (arrayRows G a) = some (log,probes) ∧
      stageWork M N (rowEntries (arrayRows G a)) log.length probes ≤ 16*M ∧
      stageSpace M N (rowEntries (arrayRows G a)) log.length ≤ 17*M := by
  have hr := arrayRows_valid positive a
  obtain ⟨log,tr,_,_⟩ := hr.decode
  obtain ⟨probes,hp,he⟩ := run_eq ec vc tr
  obtain ⟨cells,hsteps⟩ := run_shape ec vc positive a he
  have hn : N ≤ M := calc
    _ = ∑ _ : V, 1 := by simp [Fintype.card_congr vc]
    _ ≤ rowEntries (arrayRows G a) := by
      apply Finset.sum_le_sum
      intro v _
      rw [hr.size]
      exact positive v
    _ = _ := cells
  exact ⟨log, probes, he, by unfold stageWork; omega, by unfold stageSpace; omega⟩

end DeBruijn.Bidkhori.Fast
