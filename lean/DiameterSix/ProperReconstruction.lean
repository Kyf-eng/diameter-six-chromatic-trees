import DiameterSix.ProperRecognition
import DiameterSix.ProperLeaves

/-! Recognition of proper diameter-six trees against all finite trees. -/

namespace DiameterSix.ProperSpin

open DiameterSix.Graph

/-- Every proper tree of diameter six is recognized among arbitrary finite
unrooted trees by its ordinary chromatic symmetric function. Properness of
the second tree and its diameter are determined by the input invariant. -/
theorem proper_against_arbitrary {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [Fintype G.edgeSet] [Fintype H.edgeSet]
    (g : G.IsTree) (h : H.IsTree) (d : G.diam = 6) (hp : AllLeafy G)
    (he : OrdinaryCSFEq G H) : Nonempty (G ≃g H) := by
  have hq : AllLeafy H := (allLeafy_iff_of_diameterSix G g h d he).mp hp
  have e : H.diam = 6 := (diam_eq_of_ordinaryCSFEq g h he).symm.trans d
  exact proper_diameterSix G H g h d he ((tree_allLeafy_iff G g d).mp hp)
    ((tree_allLeafy_iff H h e).mp hq)

end DiameterSix.ProperSpin
