import DiameterSix.Reconstruction.BareReconstruction
import DiameterSix.Reconstruction.GeometrySoleRecovery
import DiameterSix.Reconstruction.CutsAllExcess
import DiameterSix.Reconstruction.BareSlope

/-! All remaining mixtures of bare and leafy hubs on the actual centre
shells. The final reduction also handles trees whose whole core is leafy. -/
namespace DiameterSix
open Classical SimpleGraph Graph Assembly LevelsSteiner Geometry
noncomputable section
universe u v
variable {A B C A' B' C' : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C']

theorem nonproper_signature_on_levels (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (hn : ¬AllLeafy s.graph)
    (hx : OrdinaryCSFEq s.graph t.graph) : s.signature = t.signature := by
  have he := (diam_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree t) hx).symm.trans hd
  have nz := (allLeafy_iff_bareCount_zero s hd).not.mp hn
  by_cases hs : BareAt s hd none
  · have ht := (centreBare_iff_of_csf s t hd he hx).mp hs
    have ex := Cuts.bareExcess_of_csf s t hd he hx hs ht
    exact Cuts.signature_bare_center_after_leafy s t hd he hx hs ht
      (Slope.leafyWings_of_bare_excess s t hd he hx hs ht ex)
  · by_cases one : bareCount s hd = 1
    · exact sole_leafy_signature s t hd he hx one hs
    · exact Cuts.signature_leafy_many s t hd hx hs (by omega)

theorem nonproper_centralSignature_eq {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
    (d : G.diam = 6) (e : H.diam = 6) (hn : ¬AllLeafy G) (hx : OrdinaryCSFEq G H) :
    centralSignature G g d = centralSignature H h e := by
  let i := levelsIso G g d
  let j := levelsIso H h e
  have bare := (allLeafy_iff_iso i).not.mpr hn
  exact nonproper_signature_on_levels _ _ (levels_diameter G g d) bare
    (fun n => (ordinaryCSFEq_of_iso i n).trans ((hx n).trans (ordinaryCSFEq_of_iso j n).symm))

/-- Every finite tree of diameter six is reconstructed among all finite
unrooted trees by equality of its ordinary proper-colouring polynomials. -/
theorem diameterSix_reconstruction : DiameterSixReconstruction.{u,v} :=
  diameterSix_of_bare_signature_recovery fun G H g h d e hn _ hx =>
    nonproper_centralSignature_eq G H g h d e hn hx

/-- Expanded statement with different, independently quantified vertex universes. -/
theorem diameterSix_against_arbitrary {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
    (d : G.diam = 6) (hx : OrdinaryCSFEq G H) : Nonempty (G ≃g H) :=
  diameterSix_reconstruction G H g h d hx

end
end DiameterSix
