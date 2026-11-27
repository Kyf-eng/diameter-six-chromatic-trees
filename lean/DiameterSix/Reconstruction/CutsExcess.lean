import DiameterSix.Reconstruction.CutsLeafyRecovery

/-! Recover the bare centre's excess from the actual highest star layer
whenever there are zero or at least two bare wing roots. -/
namespace DiameterSix.Cuts
open Classical Finset SimpleGraph Graph Assembly LevelsSteiner LevelsMarkings Geometry
open StarBlocks
noncomputable section

variable {A B C A' B' C' : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C']
variable (s : Levels A B C) (t : Levels A' B' C')
variable (hd : s.graph.diam = 6) (he : t.graph.diam = 6)

theorem bare_excess_except_one (hx : OrdinaryCSFEq s.graph t.graph)
    (hs : BareAt s hd none) (ht : BareAt t he none) (hk : Fintype.card (Geometry.BareWing s hd) ≠ 1) :
    (core (site s)).degree (.inl none) - 1 = (core (site t)).degree (.inl none) - 1 := by
  have arity := bareExcessPlusSum s t hd he hs ht hx
  have ec := bareWingCount_eq s t hd he (iff_of_true hs ht) hx
  by_cases hzero : Fintype.card (Geometry.BareWing s hd) = 0
  · letI : IsEmpty (Geometry.BareWing s hd) := Fintype.card_eq_zero_iff.mp hzero
    letI : IsEmpty (Geometry.BareWing t he) := Fintype.card_eq_zero_iff.mp (ec.symm.trans hzero)
    simpa using arity
  · let k := Fintype.card (Geometry.BareWing s hd)
    have many : 2 ≤ k := by dsimp only [k]; omega
    let u := (Fintype.equivFin (Geometry.BareWing s hd)).symm
    let w := u.trans (Fintype.equivOfCardEq ec)
    let E := u.trans (geometricBareEquiv s hd)
    let F := w.trans (geometricBareEquiv t he)
    apply StarBlocks.center_surplus_from_blocks many
      (fun i => sitePool s (E i).val) (fun i => sitePool t (F i).val)
      (classified_bare_of_csf s t hd he hx ((hub_zero_iff s hd none).mpr hs) ((hub_zero_iff t he none).mpr ht) E F)
    change (core (site s)).degree (.inl none) - 1 + (∑ i, (sitePool s (u i).val).card) =
      (core (site t)).degree (.inl none) - 1 + (∑ i, (sitePool t (w i).val).card)
    rw [u.sum_comp (fun i : Geometry.BareWing s hd => (sitePool s i.val).card),
      w.sum_comp (fun i : Geometry.BareWing t he => (sitePool t i.val).card)]
    exact arity

end
end DiameterSix.Cuts
