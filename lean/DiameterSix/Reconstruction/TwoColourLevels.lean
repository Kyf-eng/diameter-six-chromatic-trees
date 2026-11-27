import DiameterSix.Reconstruction.TwoColour
import DiameterSix.Reconstruction.SignatureSource
import DiameterSix.Reconstruction.GeometryMixed

namespace DiameterSix.TwoColour
open Classical Finset SimpleGraph Graph Assembly LevelsMarkings LevelsSteiner
open Geometry LeafySource
noncomputable section
variable {A B C A' B' C' F : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C'] [Field F]

def levelMeasurement (s : Levels A B C) (hd : s.graph.diam = 6) (x z t : F) : F :=
  measurement (clusterParent s hd) (CoreTypesGraph.leafCount (leafParent s hd)) x z t

private theorem level_spin (s : Levels A B C) (hd : s.graph.diam = 6) (x z t : F)
    (hx : x ≠ 0) (ht : 1-t ≠ 0) :
    spinEval s.graph (activity x t) (increment x z t) =
      t^Fintype.card (OriginalLeaves s.graph) * levelMeasurement s hd x z t := by
  let e := presentedIso s hd
  have hi := ordinaryCSFEq_of_iso e
  have h := spinEval_eq_of_ordinaryCSFEq (ThreeSpin.presentedTree_isTree _ _)
    (levels_is_tree s) hi (activity x t) (increment x z t)
  exact h.symm.trans (original_eq_measurement _ _ _ _ _ hx ht)

/-- The two products evaluated on the actual centre and wing fibres agree
for arbitrary mixtures of bare and leafy sites. The field can itself be
a function field, allowing a slope substitution. -/
theorem level_measurement_eq (s : Levels A B C) (v : Levels A' B' C')
    (hd : s.graph.diam = 6) (hx : OrdinaryCSFEq s.graph v.graph) (x z t : F)
    (hnx : x ≠ 0) (ht : t ≠ 0) (ht1 : 1-t ≠ 0) :
    let he := (diam_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree v) hx).symm.trans hd
    levelMeasurement s hd x z t = levelMeasurement v he x z t := by
  let he := (diam_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree v) hx).symm.trans hd
  have hl := (leaf_and_core_cards_of_ordinaryCSFEq s.graph (levels_is_tree s) (levels_is_tree v)
    (card_gt_two s hd) hx).1
  have obs := spinEval_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree v) hx
    (activity x t) (increment x z t)
  rw [level_spin s hd x z t hnx ht1,level_spin v he x z t hnx ht1,hl] at obs
  exact mul_left_cancel₀ (pow_ne_zero _ ht) obs

end
end DiameterSix.TwoColour
