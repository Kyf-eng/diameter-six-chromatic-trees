import DiameterSix.Reconstruction.CutsCompare
import DiameterSix.Reconstruction.GeometryArity
import DiameterSix.Reconstruction.SignatureLeafyRecovery

/-! End-to-end geometric signature recovery for the leafy-centre case with
at least two bare wing roots, against a comparison tree of arbitrary shape. -/
namespace DiameterSix.Cuts
open Classical Finset SimpleGraph Graph Assembly LevelsSteiner LevelsMarkings
open Geometry LeafySource
noncomputable section

variable {A B C A' B' C' : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C']
variable (s : Levels A B C) (t : Levels A' B' C')
variable (hd : s.graph.diam = 6) (he : t.graph.diam = 6)

private theorem match_fibres {U V : Type*} [Fintype U] [Fintype V]
    (a : U → ℕ) (b : V → ℕ) (heq : univ.val.map a = univ.val.map b) :
    ∃ e : U ≃ V, ∀ u, a u = b (e u) := by
  have card (n : ℕ) : Fintype.card {u // a u = n} = Fintype.card {v // b v = n} := by
    have eq := congrArg (Multiset.count n) heq
    simpa only [Multiset.count_map,Fintype.card_subtype,Finset.card_def,Finset.filter_val,eq_comm] using eq
  let e (n : ℕ) := Fintype.equivOfCardEq (card n)
  exact ⟨Equiv.ofFiberEquiv e, fun u => (Equiv.ofFiberEquiv_map e u).symm⟩

/-- At bare centres the ordinary cut table and the actual Steiner extremal
coefficients supply every missing bare wing and the centre pool once the
two-colour calculation has identified the paired leafy wings. The formula
also covers an empty set of bare wings. -/
theorem signature_bare_center_after_leafy (hx : OrdinaryCSFEq s.graph t.graph)
    (hs : BareAt s hd none) (ht : BareAt t he none) (leafy : leafyWings s = leafyWings t) :
    s.signature = t.signature := by
  have ec := bareWingCount_eq s t hd he (iff_of_true hs ht) hx
  let v := (Fintype.equivFin (Geometry.BareWing s hd)).symm
  let E := v.trans (geometricBareEquiv s hd)
  let E' := (v.trans (Fintype.equivOfCardEq ec)).trans (geometricBareEquiv t he)
  have cs := (hub_zero_iff s hd none).mpr hs
  have ct := (hub_zero_iff t he none).mpr ht
  have hc : Fintype.card (CenterLeaf s) = Fintype.card (CenterLeaf t) := by
    rw [←center_leafCount s hd,←center_leafCount t he]
    exact cs.trans ct.symm
  exact signature_from_mixed_top s t hd hx hc leafy _ _
    (numbered_pools s hd E).symm (numbered_pools t he E').symm
    (totalPool_of_ordinaryCSFEq s t hd hx) (classified_bare_of_csf s t hd he hx cs ct E E')

/-- From the ordinary CSF, match the numerical arities, identify the
centre weight, and recover all bare-wing pools with their multiplicities. -/
theorem leafy_many_pools (hx : OrdinaryCSFEq s.graph t.graph)
    (hs : ¬BareAt s hd none) (hcount : 2 ≤ bareCount s hd) :
    (0 < hubLeaves t he none) ∧ hubLeaves s hd none = hubLeaves t he none ∧
      bareWingPools s ≠ 0 ∧ bareWingPools s = bareWingPools t := by
  have ht : ¬BareAt t he none := fun ht => hs ((bareCentre_of_ordinaryCSFEq s t hd hx hcount).mpr ht)
  have ec := bareArityBag s t hd he hs ht hx
  obtain ⟨r,hr⟩ := match_fibres (fun i : Geometry.BareWing s hd => (sitePool s i.val).card)
    (fun i : Geometry.BareWing t he => (sitePool t i.val).card) ec
  let k := Fintype.card (Geometry.BareWing s hd)
  let v := (Fintype.equivFin (Geometry.BareWing s hd)).symm
  let E := v.trans (geometricBareEquiv s hd)
  let E' := (v.trans r).trans (geometricBareEquiv t he)
  have hk : 2 ≤ k := by
    rw [bareWingCount,if_neg hs,zero_add] at hcount
    exact hcount
  have arity (i : Fin k) : (sitePool s (E i).val).card = (sitePool t (E' i).val).card := hr (v i)
  have pos := Nat.pos_of_ne_zero fun h => hs ((hub_zero_iff s hd none).mp h)
  have pos' := Nat.pos_of_ne_zero fun h => ht ((hub_zero_iff t he none).mp h)
  obtain ⟨center,pools⟩ := leafy_pools_of_numbered s t hd he hx pos pos' hk E E' arity
  refine ⟨pos',center,?_,pools⟩
  intro empty
  have zeroSize := congrArg Multiset.card ((numbered_pools s hd E).trans empty)
  simp only [Multiset.card_map,←Finset.card_def,card_univ,Fintype.card_fin,Multiset.card_zero] at zeroSize
  omega

/-- The comparison tree's centre condition and every pool equality follow
inside the proof. The input is equality of the ordinary unrooted functions. -/
theorem signature_leafy_many (hx : OrdinaryCSFEq s.graph t.graph)
    (hs : ¬BareAt s hd none) (hcount : 2 ≤ bareCount s hd) : s.signature = t.signature := by
  let he' := (diam_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree t) hx).symm.trans hd
  obtain ⟨ht,_,nonempty,pools⟩ := leafy_many_pools s t hd he' hx hs hcount
  exact signature_from_leafy_bare_pools s hd t he'
    (Nat.pos_of_ne_zero fun hz => hs ((hub_zero_iff s hd none).mp hz)) ht hx nonempty pools

end
end DiameterSix.Cuts
