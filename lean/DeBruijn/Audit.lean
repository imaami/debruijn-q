module

public import DeBruijn.Values
public import DeBruijn.MinDiscrepancy
public import DeBruijn.Sampling
public import DeBruijn.ForwardSampling
public import DeBruijn.TreeFastInverse
public import DeBruijn.Witnesses
public import DeBruijn.SequenceOrders
public meta import Lean.Util.CollectAxioms
public meta import Lean.Elab.Command

/-!
# Audit of the axioms

`lake build` fails in this file if one of the main theorems depends on an axiom other than
the three standard axioms of Lean and Mathlib. This excludes `sorry`, which is the axiom
`sorryAx`, and `native_decide`, which adds an axiom for every use.
-/

public section

open Lean Elab Command in
/-- `#assert_standard_axioms c₁ c₂ …` fails if one of the constants depends on an axiom other
than `propext`, `Classical.choice` and `Quot.sound`. -/
elab "#assert_standard_axioms " ids:ident+ : command => do
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axioms ← collectAxioms name
    for a in axioms do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        throwErrorAt id "{name} depends on the axiom {a}"

#assert_standard_axioms
  DeBruijn.max_discrepancy
  DeBruijn.max_discrepancy_binary
  DeBruijn.CyclicWord.disc_le_of_injective
  DeBruijn.exists_euler_circuit
  DeBruijn.IsPathChain.isDeBruijn
  DeBruijn.IsPathChain.disc_eq
  DeBruijn.min_discrepancy_order_two_of_chain
  DeBruijn.min_discrepancy_order_two_le_ten
  DeBruijn.exists_pathChain
  DeBruijn.min_discrepancy_order_two
  DeBruijn.Witnesses.word33_spec
  DeBruijn.Witnesses.word34_spec
  DeBruijn.Witnesses.word35_spec
  DeBruijn.Witnesses.word43_spec
  DeBruijn.Witnesses.word53_spec
  DeBruijn.Bidkhori.treeArrayEquiv
  DeBruijn.TreeCoding.spanningTreeCode
  DeBruijn.TreeCoding.wordProbability_independent
  DeBruijn.fixed_root_sampling
  DeBruijn.fixed_root_sampling_linear
  DeBruijn.TreeCoding.Tower.sample_eq
  DeBruijn.TreeCoding.Tower.sampling_resources
  DeBruijn.TreeCoding.Tower.implementation_resources
  DeBruijn.TreeCoding.Tower.parent_word_bound
  DeBruijn.TreeCoding.Tower.counter_word_bound
  DeBruijn.Bidkhori.Fast.indexed_realizes
  DeBruijn.Bidkhori.Fast.run_pass_lengths
  DeBruijn.TreeArray.scan_spec
  DeBruijn.Bidkhori.Fast.inverseRun_correct
  DeBruijn.Bidkhori.Fast.inverseRun_passes
  DeBruijn.Best.numbered_tour
  DeBruijn.Best.followTable_eq_TR
  DeBruijn.Best.exitTable_get
  DeBruijn.Best.indexedTourEquiv_eq
  DeBruijn.arrayCyc_toArray
  DeBruijn.SequenceCode.basedSequenceCode
  DeBruijn.SequenceCode.cyclicSequenceCode
  DeBruijn.SequenceCode.binarySequenceCode
  DeBruijn.SequenceCode.probability_independent
  DeBruijn.SequenceCode.probability_sequence
