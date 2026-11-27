import DiameterSix.Reconstruction.CutsExcess
import DiameterSix.Reconstruction.SignaturePairOrientation

/-! Recover the degree excess of an actually bare centre from the ordinary CSF,
including the case of exactly two adjacent bare vertices. -/
namespace DiameterSix.Cuts
open Classical Finset SimpleGraph Graph Assembly LevelsSteiner LevelsMarkings Geometry
noncomputable section

variable {A B C A' B' C' : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C']

theorem bareExcess_of_csf (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph)
    (hs : BareAt s hd none) (ht : BareAt t he none) :
    (core (site s)).degree (.inl none) - 1 = (core (site t)).degree (.inl none) - 1 := by
  by_cases hk : Fintype.card (Geometry.BareWing s hd) = 1
  · have heq := bareWingCount_eq s t hd he (iff_of_true hs ht) hx
    apply centreExcess_of_single_bare_wing s t hd he hx hs ht
    · simpa only [Geometry.BareWing,Fintype.card_subtype] using hk
    · simpa only [Geometry.BareWing,Fintype.card_subtype] using heq.symm.trans hk
  · exact bare_excess_except_one s t hd he hx hs ht hk

end
end DiameterSix.Cuts
