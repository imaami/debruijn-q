module

public import DeBruijn.Euler
public import DeBruijn.RootedTree
public import Mathlib.Data.Finset.Card

/-! # The last-exit correspondence for a prescribed first edge -/

@[expose] public section

namespace DeBruijn.Best

variable {V E : Type*}

/-- An Euler circuit with a prescribed first edge (the rotation convention in Corollary 24). -/
structure IsTour (G : ArcGraph V E) (first : E) (l : List E) : Prop where
  nodup : l.Nodup
  all : ∀ e, e ∈ l
  head : l.head? = some first
  chain : l.IsChain (fun e f => G.dst e = G.src f)
  close : ∀ e, l.getLast? = some e → G.dst e = G.src first

end DeBruijn.Best
