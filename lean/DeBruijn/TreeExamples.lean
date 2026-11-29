module

import DeBruijn.FastTower
meta import DeBruijn.FastTower

/-!
# Reference sampler cross-checks

The expected parent letters below come from `tower_root` in
`uniform_tree.py`. Both fixtures have a nonzero root. Reading the recovered
word as a list also exercises the executable inverse.
-/

namespace DeBruijn.TreeCoding

private def checkExample {k m : ℕ} (hk : 2 ≤ k) (root : Fin m → Fin k)
    (symbols : Fin (budget k m) → Fin k) (expected : List (Option (Fin k))) : Bool :=
  let code := spanningTreeCode hk m root
  let tree := code symbols
  let parents := List.ofFn fun i => (tree.parent (wordNumber.symm i)).map (· (Fin.last m))
  let fast := (Tower.sample hk m (wordNumber root) symbols).map fun (r, table) => (r, table.toList)
  parents == expected && fast == some (wordNumber root, expected) &&
    List.ofFn (code.symm tree) == List.ofFn symbols

#guard checkExample (k := 2) (m := 3) (by decide) ![0,1,1] ![1,0,1,1]
  [some 1, some 1, some 1, none, some 0, some 1, some 1, some 0]

#guard checkExample (k := 3) (m := 2) (by decide) ![1,2] ![2,0,1,1,2,0]
  [some 1, some 1, some 1, some 0, some 2, none, some 2, some 2, some 0]

end DeBruijn.TreeCoding
