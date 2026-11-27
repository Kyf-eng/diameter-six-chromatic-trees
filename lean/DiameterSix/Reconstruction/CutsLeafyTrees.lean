import DiameterSix.Reconstruction.CutsLeafyRecovery
import DiameterSix.Reconstruction.BareReconstruction

/-! A second global recognition branch on arbitrary original finite trees:
the geometric centre has an original leaf and at least two deep roots do not. -/
namespace DiameterSix.Cuts
open Classical SimpleGraph Graph Assembly LevelsMarkings LevelsSteiner Geometry LeafySource
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

private theorem many_in_shells (s : Levels A B C) (hd : s.graph.diam = 6)
    (centre : 0 < Nat.card (CenterLeaf s))
    (many : 2 ≤ Nat.card (DiameterSix.BareWing s)) :
    ¬ BareAt s hd none ∧ 2 ≤ bareCount s hd := by
  rw [Nat.card_eq_fintype_card] at centre many
  have pos : 0 < hubLeaves s hd none := lt_of_lt_of_eq centre (center_leafCount s hd).symm
  have hs : ¬ BareAt s hd none := (hub_zero_iff s hd none).not.mp pos.ne'
  have ar := Fintype.card_congr (((geometricBareEquiv s hd).trans (bareIndexEquiv s hd)).trans (bareEquiv s hd))
  have hw : bareCount s hd = Fintype.card (Geometry.BareWing s hd) := by
    simpa only [if_neg hs,zero_add] using bareWingCount s hd
  exact ⟨hs,le_of_le_of_eq many (hw.trans ar).symm⟩

variable {V W : Type*} [Fintype V] [Fintype W]

set_option maxHeartbeats 1000000 in
/-- The centre fibre and wing fibres in these hypotheses are the actual first,
second, and third distance shells of the target tree. -/
theorem leafy_many_against_arbitrary (G : SimpleGraph V) (H : SimpleGraph W)
    (g : G.IsTree) (h : H.IsTree) (d : G.diam = 6)
    (centre : 0 < Nat.card (CenterLeaf (centreLevels G g d)))
    (many : 2 ≤ Nat.card (DiameterSix.BareWing (centreLevels G g d)))
    (hx : OrdinaryCSFEq G H) : Nonempty (G ≃g H) := by
  let e := (diam_eq_of_ordinaryCSFEq g h hx).symm.trans d
  let s := centreLevels G g d
  let t := centreLevels H h e
  let hd := levels_diameter G g d
  obtain ⟨hs,hc⟩ := many_in_shells (centreLevels G g d) (levels_diameter G g d) centre many
  have left := ordinaryCSFEq_of_iso (levelsIso G g d)
  have right := ordinaryCSFEq_of_iso (levelsIso H h e)
  exact iso_of_centralSignature_eq G H g h d e <| signature_leafy_many s t hd
    (fun j => (left j).trans ((hx j).trans (right j).symm)) hs hc

end
end DiameterSix.Cuts
