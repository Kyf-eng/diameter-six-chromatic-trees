import DiameterSix.Reconstruction.CutsLevels
import DiameterSix.Reconstruction.BareTop
import DiameterSix.Reconstruction.SignatureLeafyParameters
import DiameterSix.Reconstruction.GeometryPosition

/-! Cancel the observable highest-layer factors on two actual trees and
read their bare-wing pool polynomials. -/
namespace DiameterSix.Cuts
open Classical Finset SimpleGraph Graph Assembly LevelsSteiner LevelsMarkings
open StarBlocks CoreStarCuts CoreTypesGraph Geometry LeafySource BareComparison
noncomputable section

variable {A B C A' B' C' : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C']
variable (s : Levels A B C) (t : Levels A' B' C')
variable (hd : s.graph.diam = 6) (he : t.graph.diam = 6)

theorem hub_zero_iff (o : Site s) : hubLeaves s hd o = 0 ↔ BareAt s hd o := by
  rw [hubLeaves,countAt_eq_original]

def geometricBareEquiv : {i : Wing s // BareAt s hd (some i)} ≃ BareRoot s hd :=
  Equiv.subtypeEquivRight fun i => by simp [positiveWings,← hub_zero_iff]

def bareIndexEquiv : BareRoot s hd ≃ BareIndex s hd :=
  Equiv.subtypeEquivRight fun i => by simp [positiveWings,hubLeaves]

theorem numbered_pools {k : ℕ} (e : Fin k ≃ BareRoot s hd) :
    univ.val.map (fun i => sitePool s (e i).val) = bareWingPools s := by
  let eqv := (e.trans (bareIndexEquiv s hd)).trans (bareEquiv s hd)
  calc
    _ = univ.val.map (fun i : Fin k => wingPool s (wing s (e i).val).val) := by
      apply Multiset.map_congr rfl
      intro i _
      have eq := sitePool_eq_wingPool s (wing s (e i).val)
      rwa [show Fintype.equivFin (DeepWing s) (wing s (e i).val) = (e i).val from wingIndex_wing s _] at eq
    _ = _ := bag_reindex eqv (fun a : BareWing s => wingPool s a.val.val)

theorem sitePool_pos (i : Wing s) : 0 < (sitePool s i).card := by
  have h := cluster_at_wing s i
  rw [sitePool,Multiset.card_map, ← Finset.card_def, card_univ]
  obtain ⟨c,hc⟩ := h
  exact Fintype.card_pos_iff.mpr ⟨⟨c,hc⟩⟩

theorem observedDigits_eq (hx : OrdinaryCSFEq s.graph t.graph) :
    observedDigits s hd = observedDigits t he :=
  congrArg digitsOfRows (jointTypes_of_ordinaryCSFEq s.graph t.graph (levels_is_tree s)
    (levels_is_tree t) (card_gt_two s hd) (card_gt_two t he) hx)

/-- With both centres bare, the ordinary input fixes the classified highest
layer for any labellings of the remaining bare wings. Leafy wings are allowed. -/
theorem classified_bare_of_csf (hx : OrdinaryCSFEq s.graph t.graph)
    (hc : hubLeaves s hd none = 0) (hc' : hubLeaves t he none = 0)
    {k : ℕ} (e : Fin k ≃ BareRoot s hd) (e' : Fin k ≃ BareRoot t he) :
    classifiedTop (fun i => sitePool s (e i).val) = classifiedTop (fun i => sitePool t (e' i).val) := by
  have l := pruned_mixed_bare s hd s.graph (levels_is_tree s) (card_gt_two s hd) Iso.refl hc e
  have r := pruned_mixed_bare t he t.graph (levels_is_tree t) (card_gt_two t he) Iso.refl hc' e'
  rw [observedDigits_eq s t hd he hx] at l
  have eq := congrArg (fun P : TauRing => P.coeff ((observedDigits t he).card+1))
    (graded_pruned_eq_of_csf s.graph t.graph (levels_is_tree s) (levels_is_tree t)
      (card_gt_two s hd) (card_gt_two t he) hx)
  exact mul_left_cancel₀ (common_slot_product_ne_zero _) (l.symm.trans (eq.trans r))

/-- With both centres leafy, all polynomial evaluations used in the centre
weight and bare-wing inverse are genuine observations of the ordinary input. -/
theorem classified_leafy_of_csf (hx : OrdinaryCSFEq s.graph t.graph)
    {a d : ℕ} (hc : hubLeaves s hd none = a+1) (hc' : hubLeaves t he none = d+1)
    {k : ℕ} (e : Fin k ≃ BareRoot s hd) (e' : Fin k ≃ BareRoot t he)
    (z : ManyBareWeights.R) (v : ℕ → ManyBareWeights.R) :
    LeafyTop.classified a (fun i => sitePool s (e i).val) z v =
      LeafyTop.classified d (fun i => sitePool t (e' i).val) z v := by
  have l := pruned_mixed_leafy s hd s.graph (levels_is_tree s) (card_gt_two s hd) Iso.refl hc e
  have r := pruned_mixed_leafy t he t.graph (levels_is_tree t) (card_gt_two t he) Iso.refl hc' e'
  rw [observedDigits_eq s t hd he hx] at l
  have eq := congrArg (fun P : TauRing => P.coeff (observedDigits t he).card)
    (graded_pruned_eq_of_csf s.graph t.graph (levels_is_tree s) (levels_is_tree t)
      (card_gt_two s hd) (card_gt_two t he) hx)
  have polys := mul_left_cancel₀ (common_slot_product_ne_zero _) (l.symm.trans (eq.trans r))
  simpa only [eval_symbolicLeafyLayer] using congrArg (evalStars z v) polys

theorem leafy_pools_of_numbered (hx : OrdinaryCSFEq s.graph t.graph)
    (hc : 0 < hubLeaves s hd none) (hc' : 0 < hubLeaves t he none)
    {k : ℕ} (hk : 2 ≤ k) (e : Fin k ≃ BareRoot s hd) (e' : Fin k ≃ BareRoot t he)
    (arity : ∀ i, (sitePool s (e i).val).card = (sitePool t (e' i).val).card) :
    hubLeaves s hd none = hubLeaves t he none ∧ bareWingPools s = bareWingPools t := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨d,hd'⟩ := Nat.exists_eq_succ_of_ne_zero hc'.ne'
  obtain ⟨had,hpool⟩ := LeafyTop.recovery_from_classified hk _ _
    (fun i => sitePool_pos s (e i).val) arity
    (classified_leafy_of_csf s t hd he hx ha hd' e e')
  exact ⟨by omega, (numbered_pools s hd e).symm.trans (hpool.trans (numbered_pools t he e'))⟩

/-- Once a leafy centre's weight has been identified, even a single bare
wing is recovered from its true highest star layer. -/
theorem leafy_pools_known_weight (hx : OrdinaryCSFEq s.graph t.graph)
    {a k : ℕ} (hc : hubLeaves s hd none = a+1) (hc' : hubLeaves t he none = a+1)
    (e : Fin k ≃ BareRoot s hd) (e' : Fin k ≃ BareRoot t he) :
    bareWingPools s = bareWingPools t := by
  have heq := LeafyTop.pools_from_layer (c := a)
    (fun i => sitePool s (e i).val) (fun i => sitePool t (e' i).val)
    (fun z v => by simpa only [LeafyTop.classified_eq_layer] using
      classified_leafy_of_csf s t hd he hx hc hc' e e' z v)
  exact (numbered_pools s hd e).symm.trans (heq.trans (numbered_pools t he e'))

end
end DiameterSix.Cuts
