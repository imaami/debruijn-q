import DeBruijn.Values
import DeBruijn.MinDiscrepancy
import DeBruijn.Sampling
import DeBruijn.Witnesses

/-!
# Audit of the axioms

`lake build` fails in this file if one of the main theorems depends on an axiom other than
the three standard axioms of Lean and Mathlib. This excludes `sorry`, which is the axiom
`sorryAx`, and `native_decide`, which adds an axiom for every use.
-/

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
