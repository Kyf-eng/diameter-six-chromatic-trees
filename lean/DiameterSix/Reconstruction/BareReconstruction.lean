import DiameterSix.Reconstruction.BareTop
import DiameterSix.Reconstruction.GeometryMixed
import DiameterSix.Reconstruction.Signature
import DiameterSix.Reduction

/-! Reconstruction among arbitrary finite unrooted trees. Both the comparator's
diameter and the positions with zero adjacent original leaves are inferred
from ordinary colourings. -/

namespace DiameterSix
open Classical Finset SimpleGraph Graph Assembly LevelsMarkings LevelsSteiner
open BareComparison StarBlocks CoreStarCuts CoreTypesGraph
noncomputable section
variable {A B C A' B' C' : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C']

theorem bare_signature_on_levels (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (hs : BareLevels s) (hx : OrdinaryCSFEq s.graph t.graph) :
    s.signature = t.signature := by
  have gt := levels_is_tree s
  have ht := levels_is_tree t
  have he := (diam_eq_of_ordinaryCSFEq gt ht hx).symm.trans hd
  have hb := Geometry.bareLevels_of_ordinaryCSFEq s t hd hx hs
  have total := Geometry.totalPool_of_ordinaryCSFEq s t hd hx
  have pools : allClusters s = allClusters t :=
    (totalPool_eq_clusters s).symm.trans (total.trans (totalPool_eq_clusters t))
  apply signature_from_bare_top s t hd hx hs hb total
  have eq := graded_pruned_eq_of_csf s.graph t.graph gt ht (Geometry.card_gt_two s hd)
    (Geometry.card_gt_two t he) hx
  have first := pruned_top_of_levels s.graph gt (Geometry.card_gt_two s hd) s
    SimpleGraph.Iso.refl hd hs
  have second := pruned_top_of_levels t.graph ht (Geometry.card_gt_two t he) t
    SimpleGraph.Iso.refl he hb
  rw [eq,pools,second] at first
  exact mul_left_cancel₀ (common_slot_product_ne_zero (allClusters t)) first.symm

variable {V W : Type*} [Fintype V] [Fintype W]

abbrev centreLevels (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6) :=
  levelsOfTree G g.isConnected (ProperSpin.centre G g d)

def levelsIso (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6) :
    (centreLevels G g d).graph ≃g G :=
  treeLevelIso G g (ProperSpin.centre G g d) (ProperSpin.centre_bound G g d)

theorem levels_diameter (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6) :
    (centreLevels G g d).graph.diam = 6 :=
  (diam_eq_of_ordinaryCSFEq (levels_is_tree _) g (ordinaryCSFEq_of_iso (levelsIso G g d))).trans d

theorem card_gt_two_of_diameterSix (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6) :
    2 < Fintype.card V := by
  calc
    2 < _ := Geometry.card_gt_two _ (levels_diameter G g d)
    _ = _ := Fintype.card_congr (levelsIso G g d).toEquiv

/-- A bare interior hub has no adjacent original leaf. At diameter six these
hubs are exactly the geometric centre and the roots of all deep wings. -/
def BareHubs (G : SimpleGraph V) : Prop :=
  ∀ u : CoreVertices G, 1 < (prunedGraph G).degree u →
    ∀ l, G.Adj u.val l → ¬ originalLeaf G l

theorem bareHubs_iff_levels (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6) :
    BareHubs G ↔ BareLevels (centreLevels G g d) := by
  let s := centreLevels G g d
  let e := levelsIso G g d
  have hd := levels_diameter G g d
  have ns := Geometry.card_gt_two s hd
  have ng : 2 < Fintype.card V := (Fintype.card_congr e.toEquiv) ▸ ns
  have eq := jointTypes_of_ordinaryCSFEq s.graph G (levels_is_tree s) g ns ng (ordinaryCSFEq_of_iso e)
  exact (Geometry.bareRows_iff_hubs G g ng).symm.trans
    ((congrArg Geometry.BareRows eq).symm.to_iff.trans (Geometry.bareLevels_iff_joint s hd).symm)

/-- The single-tree coefficient identity, expressed at the centre selected
by the actual unrooted input tree. -/
theorem pruned_top_at_centre (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6)
    (hg : BareHubs G) :
    (coreSum (prunedGraph G) (originalParent G g.isConnected (card_gt_two_of_diameterSix G g d))
      (starBlock gradedSlot)).coeff
      ((allClusters (centreLevels G g d)).card + 1) =
      ((allClusters (centreLevels G g d)).map slot).prod * levelsClassifiedTop (centreLevels G g d) :=
  pruned_top_of_levels G g (card_gt_two_of_diameterSix G g d) _ (levelsIso G g d) (levels_diameter G g d) ((bareHubs_iff_levels G g d).mp hg)

theorem bare_centralSignature_eq (G : SimpleGraph V) (H : SimpleGraph W)
    (g : G.IsTree) (h : H.IsTree) (d : G.diam = 6) (hg : BareHubs G)
    (hx : OrdinaryCSFEq G H) :
    let e := (diam_eq_of_ordinaryCSFEq g h hx).symm.trans d
    centralSignature G g d = centralSignature H h e := by
  let e := (diam_eq_of_ordinaryCSFEq g h hx).symm.trans d
  have a := ordinaryCSFEq_of_iso (levelsIso G g d)
  have b := ordinaryCSFEq_of_iso (levelsIso H h e)
  exact bare_signature_on_levels _ _ (levels_diameter G g d) ((bareHubs_iff_levels G g d).mp hg)
    (fun n => (a n).trans ((hx n).trans (b n).symm))

/-- Ordinary chromatic symmetric functions recognize every diameter-six
tree with bare centre and bare deep-wing roots among all finite trees. -/
theorem bare_against_arbitrary (G : SimpleGraph V) (H : SimpleGraph W)
    (g : G.IsTree) (h : H.IsTree) (d : G.diam = 6) (hg : BareHubs G)
    (hx : OrdinaryCSFEq G H) : Nonempty (G ≃g H) :=
  iso_of_centralSignature_eq G H g h d ((diam_eq_of_ordinaryCSFEq g h hx).symm.trans d)
    (bare_centralSignature_eq G H g h d hg hx)

end
end DiameterSix
