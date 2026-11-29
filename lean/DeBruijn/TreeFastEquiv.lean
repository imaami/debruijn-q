module

public import DeBruijn.TreeBijection
public import DeBruijn.TreeFast

/-! # The indexed forward map computes the tree-array equivalence -/

@[expose] public section

namespace DeBruijn.Bidkhori.Fast

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E] {M N : ℕ}

/-- On every tree array of a graph of positive indegree the implementation returns
the root and the full parent table of the Bidkhori–Kishore bijection. -/
theorem realizes_bijection (G : ArcGraph V E) (positive : ∀ v, 0 < G.indegree v)
    (a : G.TreeArray) (ec : E ≃o Fin M) (vc : V ≃ Fin N) :
    ∃ reads ≤ M, runTree G ec vc (arrayRows G a) =
      some (((treeArrayEquiv G positive a).1, (treeArrayEquiv G positive a).2.parent),reads) := by
  obtain ⟨log,tr,_⟩ := (arrayRows_valid positive a).decode
  obtain ⟨n,hn,he⟩ := runTree_eq ec vc tr
  exact ⟨n,hn,by simpa [treeArrayEquiv_runTree G positive a] using he⟩

end DeBruijn.Bidkhori.Fast
