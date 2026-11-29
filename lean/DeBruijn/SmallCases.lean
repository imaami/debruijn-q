module

public import DeBruijn.Chain
public import DeBruijn.Search

/-!
# Order 2: the small alphabets (Sections 4 and 4.7 of the paper)

The finite computations of the proof of Theorem 2, each evaluated by the kernel of Lean:

* `k = 2` and `k = 5`: the words `0011` and `0011234402133204103142243` are de Bruijn
  sequences of order `2` with discrepancy `2`;
* `k = 3` and `k = 4`: no de Bruijn sequence of order `2` has discrepancy `2`, and one has
  discrepancy `3`;
* `k = 6, …, 10`: the four lists of Section 4.7 and the order-seven construction of
  Section 4.4 are chains.
-/

@[expose] public section

namespace DeBruijn

/-- The word `0011`. -/
def word2 : List (Fin 2) := [0, 0, 1, 1]

/-- The word `001102122`. -/
def word3 : List (Fin 3) := [0, 0, 1, 1, 0, 2, 1, 2, 2]

/-- The word `0011223302131032`. -/
def word4 : List (Fin 4) := [0, 0, 1, 1, 2, 2, 3, 3, 0, 2, 1, 3, 1, 0, 3, 2]

/-- The word `0011234402133204103142243` of Section 4. -/
def word5 : List (Fin 5) :=
  [0, 0, 1, 1, 2, 3, 4, 4, 0, 2, 1, 3, 3, 2, 0, 4, 1, 0, 3, 1, 4, 2, 2, 4, 3]

/-- For `k = 2` the word `0011` is a de Bruijn sequence of order `2` with discrepancy `2`. -/
theorem exists_disc_two_2 :
    ∃ x : CyclicWord (Fin 2) (2 ^ 2), x.IsDeBruijn 2 ∧ x.disc = 2 := by
  have hx : CyclicWord.IsDeBruijn (cyc word2 (N := 2 ^ 2) rfl) 2 :=
    isDeBruijn_cyc (N := 2 ^ 2) word2 rfl (by decide) (by decide)
  exact ⟨_, hx, le_antisymm (disc_cyc_le (N := 2 ^ 2) word2 rfl 2 (by decide))
    (hx.le_disc (by decide))⟩

/-- For `k = 5` the word `0011234402133204103142243` is a de Bruijn sequence of order `2` with
discrepancy `2`. -/
theorem exists_disc_two_5 :
    ∃ x : CyclicWord (Fin 5) (5 ^ 2), x.IsDeBruijn 2 ∧ x.disc = 2 := by
  have hx : CyclicWord.IsDeBruijn (cyc word5 (N := 5 ^ 2) rfl) 2 :=
    isDeBruijn_cyc (N := 5 ^ 2) word5 rfl (by decide) (by decide)
  exact ⟨_, hx, le_antisymm (disc_cyc_le (N := 5 ^ 2) word5 rfl 2 (by decide))
    (hx.le_disc (by decide))⟩

/-- For `k = 3` no de Bruijn sequence of order `2` has discrepancy `2`: the search finds
nothing. -/
theorem not_exists_disc_le_two_3 :
    ¬ ∃ x : CyclicWord (Fin 3) (3 ^ 2), x.IsDeBruijn 2 ∧ x.disc ≤ 2 :=
  not_exists_disc_le_two 3 (by decide) (by decide +kernel)

/-- For `k = 4` no de Bruijn sequence of order `2` has discrepancy `2`: the search finds
nothing. -/
theorem not_exists_disc_le_two_4 :
    ¬ ∃ x : CyclicWord (Fin 4) (4 ^ 2), x.IsDeBruijn 2 ∧ x.disc ≤ 2 :=
  not_exists_disc_le_two 4 (by decide) (by decide +kernel)

/-- For `k = 3` the word `001102122` is a de Bruijn sequence of order `2` with discrepancy
`3`. -/
theorem exists_disc_three_3 :
    ∃ x : CyclicWord (Fin 3) (3 ^ 2), x.IsDeBruijn 2 ∧ x.disc = 3 := by
  have hx : CyclicWord.IsDeBruijn (cyc word3 (N := 3 ^ 2) rfl) 2 :=
    isDeBruijn_cyc (N := 3 ^ 2) word3 rfl (by decide) (by decide)
  refine ⟨_, hx, le_antisymm (disc_cyc_le (N := 3 ^ 2) word3 rfl 3 (by decide)) ?_⟩
  by_contra h
  exact not_exists_disc_le_two_3 ⟨_, hx, by omega⟩

/-- For `k = 4` the word `0011223302131032` is a de Bruijn sequence of order `2` with
discrepancy `3`. -/
theorem exists_disc_three_4 :
    ∃ x : CyclicWord (Fin 4) (4 ^ 2), x.IsDeBruijn 2 ∧ x.disc = 3 := by
  have hx : CyclicWord.IsDeBruijn (cyc word4 (N := 4 ^ 2) rfl) 2 :=
    isDeBruijn_cyc (N := 4 ^ 2) word4 rfl (by decide) (by decide)
  refine ⟨_, hx, le_antisymm (disc_cyc_le (N := 4 ^ 2) word4 rfl 3 (by decide)) ?_⟩
  by_contra h
  exact not_exists_disc_le_two_4 ⟨_, hx, by omega⟩

/-! The four chains of Section 4.7. -/

/-- `012345 502143 304152 240351 132054 425310` -/
def chain6 : List (List (Fin 6)) :=
  [[0, 1, 2, 3, 4, 5], [5, 0, 2, 1, 4, 3], [3, 0, 4, 1, 5, 2], [2, 4, 0, 3, 5, 1],
   [1, 3, 2, 0, 5, 4], [4, 2, 5, 3, 1, 0]]

/-- The chain obtained by cutting the Walecki cycles at the arcs of
`Q = (0, 2, 1, 5, 4, 3, ∞)` in Section 4.4, with `∞ = 6`. -/
def chain7 : List (List (Fin 7)) :=
  [[0, 2, 1, 5, 4, 3, 6], [6, 0, 5, 1, 4, 2, 3], [3, 5, 2, 0, 1, 6, 4],
   [4, 0, 3, 1, 2, 6, 5], [5, 0, 6, 3, 2, 4, 1], [1, 3, 0, 4, 5, 6, 2],
   [2, 5, 3, 4, 6, 1, 0]]

/-- `01234567 70213546 60314275 50416372 20536174 43062571 15264073 32476510` -/
def chain8 : List (List (Fin 8)) :=
  [[0, 1, 2, 3, 4, 5, 6, 7], [7, 0, 2, 1, 3, 5, 4, 6], [6, 0, 3, 1, 4, 2, 7, 5],
   [5, 0, 4, 1, 6, 3, 7, 2], [2, 0, 5, 3, 6, 1, 7, 4], [4, 3, 0, 6, 2, 5, 7, 1],
   [1, 5, 2, 6, 4, 0, 7, 3], [3, 2, 4, 7, 6, 5, 1, 0]]

/-- `012345678 802135476 603142587 704152683 305172864 406185732 246381075 508436271
165374820` -/
def chain9 : List (List (Fin 9)) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8], [8, 0, 2, 1, 3, 5, 4, 7, 6], [6, 0, 3, 1, 4, 2, 5, 8, 7],
   [7, 0, 4, 1, 5, 2, 6, 8, 3], [3, 0, 5, 1, 7, 2, 8, 6, 4], [4, 0, 6, 1, 8, 5, 7, 3, 2],
   [2, 4, 6, 3, 8, 1, 0, 7, 5], [5, 0, 8, 4, 3, 6, 2, 7, 1], [1, 6, 5, 3, 7, 4, 8, 2, 0]]

/-- `0123456789 9021354687 7031425986 6041527938 8051624973 3061729485 5074369281 1957632084
4096537182 2647583910` -/
def chain10 : List (List (Fin 10)) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [9, 0, 2, 1, 3, 5, 4, 6, 8, 7],
   [7, 0, 3, 1, 4, 2, 5, 9, 8, 6], [6, 0, 4, 1, 5, 2, 7, 9, 3, 8],
   [8, 0, 5, 1, 6, 2, 4, 9, 7, 3], [3, 0, 6, 1, 7, 2, 9, 4, 8, 5],
   [5, 0, 7, 4, 3, 6, 9, 2, 8, 1], [1, 9, 5, 7, 6, 3, 2, 0, 8, 4],
   [4, 0, 9, 6, 5, 3, 7, 1, 8, 2], [2, 6, 4, 7, 5, 8, 3, 9, 1, 0]]

theorem isPathChain_chain6 : IsPathChain chain6 := by decide

theorem isPathChain_chain7 : IsPathChain chain7 := by decide

theorem isPathChain_chain8 : IsPathChain chain8 := by decide

theorem isPathChain_chain9 : IsPathChain chain9 := by decide

theorem isPathChain_chain10 : IsPathChain chain10 := by decide

end DeBruijn
