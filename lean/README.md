# Lean 4 formalization of "Three open questions on de Bruijn sequences"

This directory holds a Lean 4 / Mathlib formalization of the paper in the
repository root (`debruijn-three-questions.tex`, version 4.2).

**Status: work in progress.** This snapshot contains the project skeleton
only. No statement of the paper is proved here yet. The section below is
updated as files are added, and it will say for every statement of the paper
whether it is machine-checked.

## Building

    cd lean
    lake exe cache get     # prebuilt Mathlib; optional, saves a long build
    lake build

The toolchain is pinned in `lean-toolchain` (Lean 4.36.0) and Mathlib in
`lake-manifest.json` (tag `v4.36.0`).

## What is machine-checked

Nothing yet.
