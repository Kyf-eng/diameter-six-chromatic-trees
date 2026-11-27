import DiameterSix.Reconstruction.SignatureLeafyParameters
import DiameterSix.Reconstruction.SignatureFactor

/-! Assign the remaining leafy wings to their true cluster pools, including
repeated wings. The two observations used here are computed on the original
trees, with the factors of the three-colour correction cancelled before
unique factorization. -/

namespace DiameterSix.LeafySource
open Classical Finset SimpleGraph Assembly Geometry BareComparison
open Graph ThreeSpin Factorization Centre
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable (s : Levels A B C) (hd : s.graph.diam = 6)

private def factorData : Multiset WingData :=
  univ.val.map fun j : LeafyIndex s hd =>
    ⟨weight s hd j,terminalPool (clusterParent s hd) (order s hd) (.inr (.inr j)),by
      rw [wing_orders,Multiset.card_map]
      exact Multiset.card_pos.mpr (wingPool_ne_zero s (wing s j.val))⟩

private theorem forget_factors (hc : 0 < countAt s hd (.inl none)) :
    (factorData s hd).map forgetWing = (actualModel s hd hc).leafy := by
  simp only [factorData,Multiset.map_map,Function.comp_def,forgetWing]
  rfl

private theorem cluster_unit (x : ℚ) (H : Multiset ℕ) :
    PowerSeries.constantCoeff ℚ (terminalProduct x H) = 1 := by
  simpa only [←PowerSeries.coeff_zero_eq_constantCoeff_apply] using terminalProduct_zero x H

private theorem shifted_unit (x y : ℚ) (H : Multiset ℕ) :
    PowerSeries.constantCoeff ℚ (shiftedTerminal x y H) = 1 := by
  induction H using Multiset.induction_on with
  | empty => simp [shiftedTerminal]
  | cons q H ih =>
    simp only [shiftedTerminal,Multiset.map_cons,Multiset.prod_cons] at *
    simp [ih]

private theorem blue_ne_zero {x y : ℚ} (hx : 1 < x) (hxy : x < y) (H : Multiset ℕ) :
    blueFactor x y H ≠ 0 := by
  have hy : 0 < y := by linarith
  have positive : 0 < (x-y)/(1-x) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have h : 0 < PowerSeries.constantCoeff ℚ (blueFactor x y H) := by
    simp only [blueFactor,map_add,map_mul,cluster_unit,PowerSeries.constantCoeff_X,
      PowerSeries.constantCoeff_C,zero_mul,add_zero,shifted_unit,mul_one,thirdActivity,
      map_add,map_mul,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,zero_mul,add_zero]
    positivity
  intro eq
  simp [eq] at h

private theorem leafy_product_of_observation {x y : ℚ} (hx : 1 < x) (hxy : x < y)
    (B : Multiset (Multiset ℕ)) (H : Multiset ℕ) (W Z : Multiset Centre.Wing) (c a : ℕ)
    (hpool : H + pools W = H + pools Z)
    (h : centreObservable x y B H W c a = centreObservable x y B H Z c a) :
    leafyProduct x y W = leafyProduct x y Z := by
  have hB : (B.map (blueFactor x y)).prod ≠ 0 := by
    intro e
    obtain ⟨K,_,hk⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp e)
    exact blue_ne_zero hx hxy K hk
  have hH : terminalProduct x H ≠ 0 := by
    intro he
    have eq := cluster_unit x H
    simp [he] at eq
  unfold centreObservable at h
  rw [hpool] at h
  exact mul_left_cancel₀ hH (mul_left_cancel₀ hB (add_right_cancel h))

private theorem encode_leafy_injective : Function.Injective
    (fun w : WingParameters => (w.directLeaves + 1, w.clusters.map (· + 2))) := by
  rintro ⟨a,H⟩ ⟨b,J⟩ eq
  have ep : a + 1 = b + 1 := congrArg Prod.fst eq
  have eq' : H.map (· + 2) = J.map (· + 2) := congrArg Prod.snd eq
  cases Nat.add_right_cancel ep
  cases Multiset.map_injective (fun _ _ e => Nat.add_right_cancel e) eq'
  rfl

variable {A' B' C' : Type*} [Fintype A'] [Fintype B'] [Fintype C']

/-- With the nonempty multiset of bare-wing pools identified, all geometric
parameters of a leafy centre follow from the ordinary CSF against any other
leafy-centre tree. There is no restriction on its number of leafy wings. -/
theorem signature_from_leafy_bare_pools (t : Levels A' B' C') (he : t.graph.diam = 6)
    (hs : 0 < countAt s hd (.inl none)) (ht : 0 < countAt t he (.inl none))
    (h : OrdinaryCSFEq s.graph t.graph)
    (nonempty : bareWingPools s ≠ 0) (bare : bareWingPools s = bareWingPools t) :
    s.signature = t.signature := by
  let M := actualModel s hd hs
  let N := actualModel t he ht
  have bare' : M.bare = N.bare :=
    (bare_orders_from_pools s hd hs).trans ((congrArg (Multiset.map (fun H : Multiset ℕ =>
      H.map (·+2))) bare).trans (bare_orders_from_pools t he ht).symm)
  have ne : M.bare ≠ 0 := by
    intro hzero
    exact nonempty (Multiset.map_eq_zero.mp ((bare_orders_from_pools s hd hs).symm.trans hzero))
  obtain ⟨wc,da,cp⟩ := center_of_known_bare s hd t he hs ht h ne bare'
  have wc' : M.centerWeight = N.centerWeight := wc
  have da' : M.centerExcess = N.centerExcess := da
  have cp' : M.centralPool = N.centralPool := (model_central_orders s hd hs).trans
    ((congrArg (Multiset.map (·+2)) cp).trans (model_central_orders t he ht).symm)
  have hpool : M.centralPool + pools M.leafy = N.centralPool + pools N.leafy :=
    leafyResidual_of_known_bare s hd t he hs ht h bare'
  rw [cp'] at hpool
  have hdata : factorData s hd = factorData t he := by
    apply wings_of_leafy_evaluations
    intro x y hx hxy
    rw [forget_factors s hd hs,forget_factors t he ht]
    have obs := observable_eq_of_ordinaryCSFEq s hd t he hs ht h x y
      (ne_of_gt hx) (ne_of_gt (by linarith)) (ne_of_gt (by linarith)) (ne_of_lt hxy)
    change centreObservable x y M.bare M.centralPool M.leafy M.centerWeight M.centerExcess =
      centreObservable x y N.bare N.centralPool N.leafy N.centerWeight N.centerExcess at obs
    rw [bare',cp',wc',da'] at obs
    exact leafy_product_of_observation hx hxy _ _ _ _ _ _ hpool obs
  have hw : M.leafy = N.leafy := (forget_factors s hd hs).symm.trans
    ((congrArg (Multiset.map forgetWing) hdata).trans (forget_factors t he ht))
  have leaf := Multiset.map_injective encode_leafy_injective
    ((leafy_orders_from_parameters s hd hs).symm.trans (hw.trans (leafy_orders_from_parameters t he ht)))
  have direct : Fintype.card (CenterLeaf s) = Fintype.card (CenterLeaf t) := by
    rw [←center_leafCount s hd, ←center_leafCount t he]
    exact Nat.add_right_cancel wc'
  rw [signature_eq_mixed s,signature_eq_mixed t,direct,leaf,bare,cp]

end
end DiameterSix.LeafySource
