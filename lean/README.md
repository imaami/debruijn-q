# Lean proofs for *Three open questions on de Bruijn sequences*

The theorem numbers below refer to manuscript v4.2 in the repository root.
The table gives the statements checked by Lean and the scope of the complexity model.

| Result | Lean declaration | What the statement gives |
|---|---|---|
| Theorem 1 | `DeBruijn.max_discrepancy` | For every `k ≥ 2` and `n ≥ 1`, every sequence has discrepancy at most `D k n` and some sequence attains it. |
| Theorem 2 | `DeBruijn.min_discrepancy_order_two` | For every `k ≥ 2`, the minimum at order two is three for `k = 3, 4` and two otherwise. The conclusion includes attainment. |
| Chain existence in Section 4 | `DeBruijn.exists_pathChain` | For every `k ≥ 6` there is a list of Hamiltonian paths covering the directed arcs exactly once, in cyclic endpoint order. |
| Theorem 3, bijection | `DeBruijn.TreeCoding.spanningTreeCode` | An equivalence, with encoder and decoder, from words of exactly `k^m - m - 1` letters to spanning in-trees of the de Bruijn graph at the specified root. |
| Theorem 3, randomness | `DeBruijn.fixed_root_sampling` | Independent uniform letters give every tree probability `1 / k^(k^m - m - 1)`. Any surjective fixed-length sampler needs at least that many letters. |
| Theorem 3, complexity | `DeBruijn.fixed_root_sampling_linear` | The numbered sampler returns the tree of the bijection. The model's charges for table passes, cursor probes and reserved word slots are linear in `V = k^m`. |

## Build and check

Install Elan so that `lake` is on the path. From the repository root run

```sh
make -C lean cache
make -C lean check
```

The first command downloads the precompiled Mathlib modules used by the project.
The second runs the default Lake target, including the axiom audit and the
sampler examples, and fails on any build warning. It also works without the
cache, at the cost of compiling the dependencies locally. Elan reads the Lean
version from `lean-toolchain`, and Lake reads dependency revisions from
`lake-manifest.json`.

The **Lean** GitHub Actions workflow runs the same commands on Ubuntu for
pushes and pull requests touching the project. It also declares
`workflow_dispatch` for repositories whose default branch contains the workflow.

For a separate kernel replay of the compiled project declarations, run
`make -C lean replay`. It starts one checker process per module with the
same pinned dependencies.

## Discrepancy and chains

`CyclicWord α N` is a function from `ZMod N` to the alphabet. For positive
`N` it has `N` cyclic positions. At modulus zero its positions are integers.
`IsDeBruijn n` requires exactly one position for each length-`n` word.
`disc` maximizes the difference between two symbol counts over all cyclic
factors of lengths one through `N`. Both discrepancy theorems use these
same definitions.

| Part of v4.2 | Proof files under `DeBruijn/` |
|---|---|
| Euler circuits, window bound, positive-score sum and achieving the maximum (Section 3) | `Euler`, `Graph`, `UpperBound`, `Counting`, `LowerBound`, `Values` |
| Definition 14 and Proposition 15, indexed blocks and lists of paths | `Blocks`, `Chain`, `ChainRows` |
| Lemmas 16–18, Walecki cycles, rainbow cuts and the two lifts | `Rainbow`, `Walecki`, `OddRainbow`, `Lift`, `RainbowLift`, `TranslatedRainbow`, `SecondRainbow`, `SecondLift`, `DoubleRainbow` |
| Orders congruent to two modulo four | `Sandved` |
| Small cases and the unconditional Theorem 2 | `Search`, `SmallCases`, `Order2`, `MinDiscrepancy` |
| All five printed higher-order words in Section 4.8 | `Check`, `Witnesses` |

For `k ≡ 2 (mod 4)` the proof uses Sandved's direct construction, also given
in `order2_chain.py`. This supplies that entire residue class without the
doubling argument of Lemma 19. For `k = 3, 4`, the proof that discrepancy two
is impossible includes completeness of the search. The five Section 4.8
certificates check both the cyclic windows and the attained discrepancy in
the Lean kernel, including the 243-symbol ternary word of order five.

## Fixed-root sampling

`ArcGraph.InTree` records one outgoing parent edge per nonroot vertex and a
proof that following parents reaches the prescribed root. Edge identities
distinguish parallel edges. The construction proves the two-sided
Bidkhori–Kishore map on finite directed multigraphs with positive indegree,
redirects the prescribed root edge to a new sink, and composes the resulting
bijections along successive prefixes of the root.

| Part of v4.2 | Proof files under `DeBruijn/` |
|---|---|
| Bidkhori–Kishore bijection and its two inverses (Theorem 21) | `TreeArrayRows`, `TreeDecode`, `TreeEncode`, `TreeBijection` |
| Root redirection and de Bruijn line graphs (Lemma 22) | `RootedTree`, `TreeStage` |
| Prefix composition, input addresses and output distribution | `TreeCoding`, `TreeSlots`, `TreeNumbering`, `TreeUniform`, `Sampling` |
| Least-ready cursor, occurrence counters, forward and inverse array walks (Lemma 23) | `TreeArray`, `TreeCounters`, `TreeFast`, `TreeFastEquiv`, `TreeFastInverse` |
| Numbered sampler, pass counts and storage charges | `TreeIndexed`, `TreeDigitTable`, `TowerRows`, `TreeCost`, `TowerCost`, `FastTower`, `ForwardSampling` |
| Executable fixtures with nonzero roots | `TreeExamples` |

The executable entry point is `DeBruijn.TreeCoding.Tower.sample`. It returns
the big-endian root address and a table with one optional parent letter per
vertex. The build exercises the indexed sampler, the reference bijection and
its inverse on the same Python fixtures.

For `V = k^m`, Lean bounds the work charge by `36V` visits and the storage
charge by `23V` logical word slots, including the input and root bookkeeping.
The traversal counts cursor probes as it runs. The other charges use the sizes
of the row tables and the emitted transcript, including the passes that reverse
the transcript. `Bidkhori.Fast.run_pass_lengths` proves the relevant lengths
for each successful stage on a valid tree array.

To transfer these bounds to a particular RAM implementation,
`TreeCoding.Tower.implementation_resources` requires per-stage bounds on its
primitive operations and live words at fixed prices per visit and slot. The
caller supplies those bounds, including the cost of indexing and updating
tables. The formalization leaves that obligation open for Lean's compiled code.

## From trees to de Bruijn sequences

Corollary 24 combines the tree code with a permutation of the remaining
`k-1` exits at each vertex. `SequenceCode.basedSequenceCode` enumerates the
words beginning at the specified zero loop. `SequenceCode.cyclicSequenceCode`
identifies them with cyclic words modulo rotation. The binary specialization
`SequenceCode.binarySequenceCode` uses exactly `2^m - m - 1` bits. The BEST
bijection and its indexed traversal are in `BestTour`. The encoder performs
one queue read and one write per edge and materializes the tour in an array
for symbol lookups. The inverse groups edges by source in one pass and restores
their order within each row. `SequenceExamples` checks a ternary encoding and
recovers both the tree input and the local permutations. Under independent
uniform letters and local orders, `SequenceCode.probability_sequence` gives
each rotation class the same exact rational probability.

## Proof audit and scope

`DeBruijn/Audit.lean` collects the transitive axioms of the main declarations.
It fails the build on any axiom outside `propext`, `Classical.choice` and
`Quot.sound`, including `sorryAx` and axioms introduced by native decision
procedures.

The binary specialization of Theorem 1 is `max_discrepancy_binary`. The
historical identification of the specific Gabrić–Sawada sequence
`DB_max(n)` uses their external Theorem 5.3. The asymptotic remarks, empirical
tables and the mean running time of Wilson's randomized algorithm
(Proposition 25) are outside the three main proofs.
