import DiameterSix.Factorization
import DiameterSix.Centre
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Fin.VecNotation

/-! Equality of the corrected three-colour products at rational
specializations implies equality of all irreducible leafy-wing factors. -/

namespace DiameterSix.LeafySource
open Classical Factorization Polynomial
open scoped Polynomial
noncomputable section

def forgetWing (d : WingData) : Centre.Wing := (d.weight,d.clusterOrders)

private def clusterAt {R : Type*} [CommSemiring R] (H : Multiset ℕ) (t x : R) : R :=
  (H.map fun q => 1+t*x^q).prod

private def productAt {R : Type*} [CommSemiring R] (W : Multiset WingData) (t x y : R) : R :=
  (W.map fun d => clusterAt d.clusterOrders t x + t*x^d.weight*y^d.clusterOrders.card).prod

private theorem map_clusterAt {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (H : Multiset ℕ) (t x : R) : f (clusterAt H t x) = clusterAt H (f t) (f x) := by
  simp [clusterAt,map_multiset_prod,Multiset.map_map,Function.comp_def]

private theorem map_productAt {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (W : Multiset WingData) (t x y : R) :
    f (productAt W t x y) = productAt W (f t) (f x) (f y) := by
  simp [productAt,map_multiset_prod,Multiset.map_map,Function.comp_def,map_clusterAt]

private theorem product_series (W : Multiset WingData) (x y : ℚ) :
    ((productAt W X (C x) (C y) : ℚ[X]) : PowerSeries ℚ) =
      Centre.leafyProduct x y (W.map forgetWing) := by
  have e := map_productAt (coeToPowerSeries.ringHom (R := ℚ)) W X (C x) (C y)
  rw [show ((productAt W X (C x) (C y) : ℚ[X]) : PowerSeries ℚ) =
      coeToPowerSeries.ringHom (productAt W X (C x) (C y)) from rfl,e]
  simp only [coeToPowerSeries.ringHom_apply,coe_X,coe_C,productAt,clusterAt,Centre.leafyProduct,
    Centre.terminalProduct,forgetWing,Multiset.map_map,Function.comp_def,map_mul,map_pow,mul_assoc]

private theorem evalAt (f : Multiset WingData) (t x y : ℚ[X]) (q : ℚ) :
    (productAt f t x y).eval q = productAt f (t.eval q) (x.eval q) (y.eval q) :=
  map_productAt (evalRingHom q) f t x y

private theorem unrestrict (F G : Multiset WingData)
    (h : ∀ (t x y : ℚ), 1 < x → x < y → productAt F t x y = productAt G t x y) :
    ∀ (t x y : ℚ), productAt F t x y = productAt G t x y := by
  have yy (t x : ℚ) (hx : 1 < x) (y : ℚ) : productAt F t x y = productAt G t x y := by
    have e : productAt F (C t) (C x) X = productAt G (C t) (C x) X :=
      eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite x).mono (fun z hz => by
        simpa only [Set.mem_setOf_eq,evalAt,eval_C,eval_X] using h t x z hx hz))
    simpa only [evalAt,eval_C,eval_X] using congrArg (eval y) e
  intro t x y
  have e : productAt F (C t) X (C y) = productAt G (C t) X (C y) :=
    eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (1 : ℚ)).mono (fun z hz => by
      simpa only [Set.mem_setOf_eq,evalAt,eval_C,eval_X] using yy t z hz y))
  simpa only [evalAt,eval_C,eval_X] using congrArg (eval x) e

private theorem universal_product (F G : Multiset WingData)
    (h : ∀ (t x y : ℚ), productAt F t x y = productAt G t x y) {R : Type*}
    [CommRing R] [Algebra ℚ R] (t x y : R) : productAt F t x y = productAt G t x y := by
  let v := (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℚ)
  have identity : productAt F (v 0) (v 1) (v 2) = productAt G (v 0) (v 1) (v 2) := by
    apply MvPolynomial.funext
    intro z
    rw [map_productAt,map_productAt]
    exact h _ _ _
  let phi := (MvPolynomial.aeval ![t,x,y] : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] R).toRingHom
  have e := congrArg phi identity
  simpa [phi,v,map_productAt] using e

private theorem ratCluster (H : Multiset ℕ) :
    clusterAt H (X : (RatFunc ℚ)[X]) (C RatFunc.X) = poolPolynomial H := by
  unfold clusterAt poolPolynomial
  congr 1
  apply Multiset.map_congr rfl
  intro q _
  simp only [←map_pow]
  rw [mul_comm X, C_mul_X_eq_monomial]

private theorem factors_at (W : Multiset WingData) :
    productAt W (C X) (C (C (RatFunc.X : RatFunc ℚ))) X = (W.map WingData.factor).prod := by
  unfold productAt
  congr 1
  apply Multiset.map_congr rfl
  intro d _
  rw [← map_clusterAt C,ratCluster]
  simp only [WingData.factor,wing,map_mul,map_pow]

/-- A rational open region suffices for full wing recovery. A power series
identity there first gives a polynomial identity in t, x and y, then gives
the product over the rational function field used for unique factorization. -/
theorem wings_of_leafy_evaluations (F G : Multiset WingData)
    (obs : ∀ x y : ℚ, 1 < x → x < y →
      Centre.leafyProduct x y (F.map forgetWing) = Centre.leafyProduct x y (G.map forgetWing)) :
    F = G := by
  have h (t x y : ℚ) (hx : 1 < x) (hxy : x < y) : productAt F t x y = productAt G t x y := by
    have e := coe_injective ℚ ((product_series F x y).trans ((obs x y hx hxy).trans (product_series G x y).symm))
    simpa only [evalAt,eval_C,eval_X] using congrArg (eval t) e
  apply leafyWingProduct_injective
  change (F.map WingData.factor).prod = (G.map WingData.factor).prod
  rw [← factors_at,← factors_at]
  exact universal_product F G (unrestrict F G h) _ _ _

end
end DiameterSix.LeafySource
