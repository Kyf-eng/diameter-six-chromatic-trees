import DiameterSix.Reconstruction.GeometrySole
import DiameterSix.Reconstruction.CutsCompare
import DiameterSix.Reconstruction.SignatureLeafyRecovery

/-! Recovery with one bare wing at a leafy centre. Its actual first-order
neighbour types distinguish the centre and identify its weight. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph Graph Assembly LevelsMarkings LevelsSteiner CoreTypesGraph
open Cuts LeafySource
noncomputable section
variable {A B C A' B' C' : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C']

theorem bareWingPools_eq_of_sole (s : Levels A B C) (t : Levels A' B' C') (hd : s.graph.diam = 6)
    (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph) (hn : bareCount s hd = 1) :
    bareWingPools s = bareWingPools t := by
  have ht := (bareCount_eq_of_ordinaryCSFEq s t hd he hx).symm.trans hn
  have ec := bareWingCount_eq s t hd he (sole_centre_status s t hd he hx hn) hx
  let e := (Fintype.equivFin (Geometry.BareWing s hd)).symm
  let f := e.trans (Fintype.equivOfCardEq ec)
  rw [←numbered_pools s hd (e.trans (geometricBareEquiv s hd)),
    ←numbered_pools t he (f.trans (geometricBareEquiv t he))]
  apply Multiset.map_congr rfl
  intro i _
  exact sole_terminal_parameters s t hd he hx (some (e i).val) (some (f i).val)
    (sole_bare_vertex_of_site s hd hn _ (e i).property)
    (sole_bare_vertex_of_site t he ht _ (f i).property)

theorem sole_leafy_signature (s : Levels A B C) (t : Levels A' B' C') (hd : s.graph.diam = 6)
    (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph) (hn : bareCount s hd = 1)
    (hs : ¬ BareAt s hd none) : s.signature = t.signature := by
  have ht := mt (sole_centre_status s t hd he hx hn).mpr hs
  let k := Fintype.card (Geometry.BareWing s hd)
  let e := (Fintype.equivFin (Geometry.BareWing s hd)).symm.trans (geometricBareEquiv s hd)
  have hk : k=1 := by rwa [bareWingCount,if_neg hs,zero_add] at hn
  have pos := Nat.pos_of_ne_zero (fun e => hs ((hub_zero_iff s hd none).mp e))
  have pos' := Nat.pos_of_ne_zero (fun e => ht ((hub_zero_iff t he none).mp e))
  have bags := bareWingPools_eq_of_sole s t hd he hx hn
  have nonempty : bareWingPools s ≠ 0 := by
    intro h
    have size := congrArg Multiset.card ((numbered_pools s hd e).trans h)
    simp only [Multiset.card_map,←Finset.card_def,card_univ,Fintype.card_fin,Multiset.card_zero] at size
    change k=0 at size
    omega
  exact signature_from_leafy_bare_pools s hd t he pos pos' hx nonempty bags

end
end DiameterSix.Geometry
