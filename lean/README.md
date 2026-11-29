# Lean 4 formalization of "Three open questions on de Bruijn sequences"

This directory holds a Lean 4 / Mathlib formalization of the paper in the
repository root (`debruijn-three-questions.tex`, version 4.2).

**Status: work in progress.** Theorem 1 of the paper is machine-checked in
full. Of Theorem 2, the cases `k ≤ 10` other than `k = 7` are machine-checked,
and so is the reduction of every `k ≥ 6` to the existence of a chain
(Proposition 12); the construction of a chain for every `k ≥ 6`
(Sections 4.2 to 4.6) is not formalized yet. Theorem 3 is not formalized.
The tables below say for every statement whether it is machine-checked.

Nothing in this directory uses `sorry`, an additional axiom or
`native_decide`: the theorems depend only on the three standard axioms of
Lean and Mathlib (`propext`, `Classical.choice`, `Quot.sound`). The file
`DeBruijn/Audit.lean` checks this for the main theorems during the build.

## Building

    cd lean
    lake exe cache get     # prebuilt Mathlib; optional, saves a long build
    lake build

The toolchain is pinned in `lean-toolchain` (Lean 4.36.0) and Mathlib in
`lake-manifest.json` (tag `v4.36.0`).

## The definitions

They are in `DeBruijn/Basic.lean` and follow Section 2 of the paper.

* `CyclicWord α N` is `ZMod N → α`: a word of length `N` whose indices are
  read modulo `N`.
* `x.count i ℓ a` is the number of the symbols `a` in the factor
  `x_i ⋯ x_{i+ℓ-1}`.
* `x.IsDeBruijn n`: every word of length `n` is `x_i ⋯ x_{i+n-1}` for
  exactly one `i` modulo `N`.
* `x.disc`: the largest value of `|f|_a - |f|_c` over the factors `f` with
  `1 ≤ |f| ≤ N` and the symbols `a`, `c`. The lemma `disc_le_iff` restates
  it: `x.disc ≤ d` exactly if `|f|_a ≤ |f|_c + d` for all of them.
* `D k n = ∑_{t=1}^{n} C(n-1,t-1) (k-2)^(n-t) C(t-1,⌊t/2⌋) + ⌊n/2⌋`.

## What is machine-checked

| Paper | Lean | File |
|---|---|---|
| Theorem 1 (`thm:max`) | `max_discrepancy` | `LowerBound.lean` |
| Theorem 1, binary case | `max_discrepancy_binary`, `D_two` | `Values.lean` |
| Table of `D(k,n)`, `D(k,1)=1`, `D(k,2)=k` | `example`s, `D_one`, `D_order_two` | `Values.lean` |
| Euler's theorem (quoted in Section 2) | `exists_euler_circuit` | `Euler.lean` |
| Lemma 3 (`lem:labels`) | `closed_walk_apply`, `isDeBruijn_of_closed_walk` | `Graph.lean` |
| Lemmas 4, 5 (`lem:id`, `lem:block`) | inside `window_bound` | `UpperBound.lean` |
| Lemma 6 (`lem:P`) | `sum_pos_score` | `Counting.lean` |
| Proposition 7 (`prop:upper`) | `CyclicWord.IsDeBruijn.disc_le` | `UpperBound.lean` |
| Remark 8 (`rem:general`) | `window_bound`, `CyclicWord.disc_le_of_injective` | `UpperBound.lean` |
| Lemma 9 (`lem:facts`) | `balanced`, `push_iterate`, `exists_circuit_pos`, `exists_circuit_nonpos` | `Graph.lean`, `LowerBound.lean` |
| Proposition 10 (`prop:lower`) | `exists_deBruijn_with_factor` | `LowerBound.lean` |

| Section 2: discrepancy at least `n` | `CyclicWord.IsDeBruijn.le_disc` | `Check.lean` |
| Definition 11 (chain) | `IsPathChain` | `Chain.lean` |
| Proposition 12 (`prop:blocks`) | `IsPathChain.isDeBruijn`, `IsPathChain.disc_eq`, `IsBlockChain.exists_last`, `IsBlockChain.last_inj` | `Chain.lean`, `Blocks.lean` |
| Theorem 2, `k = 2` and `k = 5` | `exists_disc_two_2`, `exists_disc_two_5` | `SmallCases.lean` |
| Theorem 2, `k = 3` and `k = 4` | `not_exists_disc_le_two_3`, `not_exists_disc_le_two_4`, `exists_disc_three_3`, `exists_disc_three_4` | `SmallCases.lean`, `Search.lean` |
| The four chains of Section 4.7 | `isPathChain_chain6`, `_chain8`, `_chain9`, `_chain10` | `SmallCases.lean` |
| Theorem 2 (`thm:order2`) for `2 ≤ k ≤ 10`, `k ≠ 7` | `min_discrepancy_order_two_small` | `Order2.lean` |
| Theorem 2 for `k ≥ 6`, given a chain on `k` symbols | `min_discrepancy_order_two_of_chain` | `Order2.lean` |

The statement of Theorem 1 in Lean:

    theorem max_discrepancy (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
        (∀ x : CyclicWord (Fin k) (k ^ n), x.IsDeBruijn n → x.disc ≤ D k n) ∧
          ∃ x : CyclicWord (Fin k) (k ^ n), x.IsDeBruijn n ∧ x.disc = D k n

Two remarks on how the proofs differ from the text.

* The proofs of the paper are for `n ≥ 2` and treat `n = 1` apart. The Lean
  proofs work for every `n ≥ 1` at once.
* Lemma 6 is proved as in the paper, by the sum over the number `t` of the
  positions that hold `a` or `c`, but through a recursion on the length of
  the word in place of the count of the sets of positions. The second form
  of the lemma, which the paper adds after it, is not formalized.

Three remarks on the finite computations of Section 4.

* They are evaluated by the kernel of Lean through `decide`, not by compiled
  code. The sequences and chains are tested by the functions of
  `Check.lean` and by the decidable definition of a chain.
* For `k = 3` and `k = 4` the paper reports a search through all sequences.
  `Search.lean` has a search with the same result and the proof that it
  misses no sequence (`not_exists_disc_le_two`): a sequence is read from its
  factor `00`, and a beginning is given up when a pair of successive symbols
  repeats or a factor has three more symbols of one kind than of another.
  The proof by hand for `k = 3` in Section 4.7 is not formalized; the search
  covers that case.
* The paper does not print a sequence of discrepancy `3` for `k = 3` and
  `k = 4`. The Lean files use `001102122` and `0011223302131032`.

## What is not machine-checked

* Theorem 1 says in addition that, together with Theorem 5.3 of Gabrić and
  Sawada, it proves their Conjecture 5.5. That theorem is about their
  sequence `DB_max(n)` and is not formalized, and neither is the paragraph
  of the paper that identifies `DB_max(n)` with a sequence of
  Proposition 10. What is checked is the second half of the conjecture: the
  number is the largest possible discrepancy.
* The asymptotic remark at the end of Section 3 and the paragraph on the
  lexicographically least sequence.
* Theorem 2 for `k = 7` and for `k ≥ 11`: Lemmas 13, 14, 15 and 16 and the
  paths of Sections 4.4 and 4.5, which give a chain for every `k ≥ 6`.
* The remarks of Section 4 on the literature, Remark 17 and the five
  sequences of Section 4.8.
* Section 5 (Theorem 3, Proposition 21 and the remarks).
