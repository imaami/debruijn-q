module

public import DeBruijn.TreeFast
public import DeBruijn.TreeArrayRows

/-! # Resource bounds for an initialized stage

The unit of work here is one iteration of a straight-line indexed RAM block.
Edge addresses, vertex addresses and both endpoint maps are assumed available
in constant word operations, as in Lemma 23. For de Bruijn graphs their
arithmetic expressions are proved in `TreeNumbering` and `TreeSlots`.
The bounds count the logical tables and their contents in this model;
they do not model the Lean VM's allocator or execution time.
-/

@[expose] public section

namespace DeBruijn.Bidkhori.Fast

variable {V E : Type*} [Fintype V] [DecidableEq V] [LinearOrder E] [Fintype E]
variable {M N : ℕ} {G : ArcGraph V E}

/-- Initializing the counter and parent vectors visits two edge tables.
Row enumeration and table setup need two vertex passes. The rows may be
materialized twice (for the row table and for initialization) in addition to
the histogram pass. Each emitted item accounts for one elimination, one
visit in the last-element lookup, and one output scatter. The high-water
scan adds its measured number of probes. -/
def stageWork (edges vertices cells steps probes : ℕ) : ℕ :=
  2*edges + 2*vertices + 3*cells + 3*steps + probes

/-- Word slots excluding a constant number of registers. Reserve two edge
vectors (counts and parents), two tables of row heads, two copies of linked
input cells (entry and next), and four words per emitted step (key, value,
next and one temporary slot for a linear traversal). Options use a sentinel
in the appropriate numbered alphabet. -/
def stageSpace (edges vertices cells steps : ℕ) : ℕ :=
  2*edges + 2*vertices + 4*cells + 4*steps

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

/-- The work and space bounds concern the transcript actually returned by
`Fast.run`. Its length, the initialized cell count, and the scan work come
from the decoded tree array. The two constants are independent of both
graph dimensions. -/
theorem stage_resources (ec : E ≃o Fin M) (vc : V ≃ Fin N)
    (positive : ∀ v, 0 < G.indegree v) (a : G.TreeArray) :
    ∃ log probes, run G ec vc (arrayRows G a) = some (log,probes) ∧
      stageWork M N (rowEntries (arrayRows G a)) log.length probes ≤ 16*M ∧
      stageSpace M N (rowEntries (arrayRows G a)) log.length ≤ 12*M := by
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
