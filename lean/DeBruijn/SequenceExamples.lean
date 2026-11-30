module

import DeBruijn.SequenceOrders
meta import DeBruijn.SequenceOrders

/-! # Reference check for the indexed BEST encoder and decoder

For the ternary order-two word below, `uniform_tree.py` uses the tree input
`[2]` and reverses the two free exits at vertices 0 and 2.
-/

namespace DeBruijn.SequenceCode

private def ternaryRoundTrip : Bool :=
  let code := basedSequenceCode (k := 3) (by decide) 1
  let orders (v : Fin 1 → Fin 3) : Equiv.Perm (Fin 2) :=
    if v 0 = 1 then Equiv.refl _ else Equiv.swap 0 1
  let word := code (fun _ => 2, orders)
  let (symbols, recovered) := code.symm word
  let letters := (List.finRange 9).map fun i => word.val.val (i.val : ZMod 9)
  letters == [0, 0, 2, 2, 1, 0, 1, 1, 2] && List.ofFn symbols == [2] &&
    (List.finRange 3).all fun v => List.ofFn (recovered ![v]) == List.ofFn (orders ![v])

#guard ternaryRoundTrip

end DeBruijn.SequenceCode
