import DiameterSix.Reconstruction.SlopeRecovery
import DiameterSix.Reconstruction.SlopeGeometry

/-! Recover the paired leaf counts and terminal multisets of every
leaf-adjacent deep wing from the ordinary input at a bare centre. -/
namespace DiameterSix.Slope
open Classical Finset SimpleGraph Graph Assembly LevelsMarkings LevelsSteiner
open Geometry LeafySource BareComparison CoreTypesGraph
noncomputable section
variable {A B C A' B' C' : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C']

theorem leafyWings_of_bare_excess (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph)
    (hs : BareAt s hd none) (ht : BareAt t he none)
    (excess : (Cuts.core (site s)).degree (.inl none)-1 = (Cuts.core (site t)).degree (.inl none)-1) :
    leafyWings s = leafyWings t := by
  have zs : actualDirect s hd = 0 := (actualDirect_eq s hd).trans ((countAt_eq_original s hd _).trans hs)
  have zt : actualDirect t he = 0 := (actualDirect_eq t he).trans ((countAt_eq_original t he _).trans ht)
  have ed := (actualExcess_eq s hd).trans (excess.trans (actualExcess_eq t he).symm)
  have hp : 0 < actualExcess s hd := by
    rw [actualExcess_eq]
    have g := coreDegree_pivot s hd none
    omega
  have eq := congrArg (fun r : Multiset (ℕ × ℕ) => (r.map hubEntry).sum)
    (jointTypes_of_ordinaryCSFEq s.graph t.graph (levels_is_tree s) (levels_is_tree t)
      (card_gt_two s hd) (card_gt_two t he) hx)
  change ((jointTypes _ _ _).map hubEntry).sum = ((jointTypes _ _ _).map hubEntry).sum at eq
  rw [hubs_from_joint s hd,hubs_from_joint t he,excess,zs,zt] at eq
  have pools : totalPool (actualPool s hd) (actualWings s hd) =
      totalPool (actualPool t he) (actualWings t he) := by
    rw [totalPool,totalPool,actualPool_eq,actualPool_eq,all_actual_pools,all_actual_pools]
    exact totalPool_of_ordinaryCSFEq s t hd hx
  have r := recover_positive hp (actualWings_pos s hd) (actualWings_pos t he)
    (add_left_cancel eq) pools (by
      intro x z u nx nu n1
      have f := actual_twoProducts_eq s t hd he hx x z u nx nu n1
      simpa only [zs,zt,←ed] using f)
  rw [positive_actual,positive_actual] at r
  exact Multiset.map_injective encodeWing_injective r

end
end DiameterSix.Slope
