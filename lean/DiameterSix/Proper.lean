import DiameterSix.Factorization
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! Reconstruction from the independent-set projection at a proper centre. -/

noncomputable section

namespace DiameterSix.Proper

open Polynomial DiameterSix.Factorization
open scoped Polynomial

abbrev K := RatFunc ℚ
private abbrev z : K := RatFunc.X

structure Data where
  centerWeight : ℕ
  centerPool : Multiset ℕ
  wings : Multiset WingData
  many : 2 ≤ wings.card

def Data.centerDegree (p : Data) := p.wings.card + p.centerPool.card - 1
def Data.wingPool (p : Data) := p.wings.bind WingData.clusterOrders
def Data.totalPool (p : Data) := p.centerPool + p.wingPool
def Data.hubs (p : Data) :=
  (p.centerDegree,p.centerWeight) ::ₘ p.wings.map (fun w => (w.clusterOrders.card,w.weight))
def wingDegreeSum (w : Multiset WingData) := (w.map (fun i => i.clusterOrders.card)).sum
def wingWeightSum (w : Multiset WingData) := (w.map WingData.weight).sum

def Data.independent (p : Data) : Polynomial (Polynomial K) :=
  C (poolPolynomial p.centerPool) * (p.wings.map WingData.factor).prod +
    C ((poolPolynomial p.wingPool * C (z^p.centerWeight)) * X) * X^p.centerDegree

private theorem pool_const (s : Multiset ℕ) : (poolPolynomial s).coeff 0 = 1 :=
  (coeff_zero_eq_eval_zero _).trans (pool_zero _)

private theorem pool_ne (s : Multiset ℕ) : poolPolynomial s ≠ 0 := by
  intro h
  have hz := pool_zero s
  simp [h] at hz

private theorem exponent_injective : Function.Injective (fun n : ℕ => z^n) := by
  intro a b h
  have he : (X : Polynomial ℚ)^a = X^b :=
    IsFractionRing.injective _ (RatFunc ℚ) (by simpa only [map_pow, RatFunc.algebraMap_X] using h)
  simpa using congrArg natDegree he

private theorem productLead (s : Multiset WingData) :
    (s.map WingData.factor).prod.natDegree = wingDegreeSum s ∧
    (s.map WingData.factor).prod.leadingCoeff = C (z^wingWeightSum s) * X ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [wingDegreeSum, wingWeightSum]
  | cons a s ih =>
    have hw : a.factor.natDegree = a.clusterOrders.card :=
      wing_degree _ (u := z^a.weight) (pow_ne_zero _ RatFunc.X_ne_zero) _
    have hl : a.factor.leadingCoeff = X * C (z^a.weight) := by
      rw [leadingCoeff, hw]
      exact wing_coeff_k _ _ a.nonempty
    have hne : (s.map WingData.factor).prod ≠ 0 := by
      apply leadingCoeff_ne_zero.mp
      rw [ih.2]
      exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ RatFunc.X_ne_zero)) (pow_ne_zero _ X_ne_zero)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, leadingCoeff_mul,
      natDegree_mul a.factor_irreducible.ne_zero hne, hw, hl, ih.1, ih.2,
      wingDegreeSum, wingWeightSum, Multiset.sum_cons, pow_add, map_mul, pow_succ, true_and]
    ring

private theorem topLayer (s : Data) :
    s.independent.coeff (wingDegreeSum s.wings) =
    (poolPolynomial s.centerPool * C (z^wingWeightSum s.wings)) * X^s.wings.card +
    if wingDegreeSum s.wings = s.centerDegree
      then (poolPolynomial s.wingPool * C (z^s.centerWeight)) * X else 0 := by
  have h := productLead s.wings
  have hc : (s.wings.map WingData.factor).prod.coeff (wingDegreeSum s.wings) =
      C (z^wingWeightSum s.wings) * X ^ s.wings.card := by
    rw [← h.1, coeff_natDegree, h.2]
  simp only [Data.independent, coeff_add, coeff_C_mul, hc, coeff_C_mul_X_pow, mul_assoc]
  by_cases hd : wingDegreeSum s.wings = s.centerDegree <;> simp [coeff_X_pow, hd, mul_assoc]

/-- The degree extracted from the singleton and pair independent layers: the
residual edge sum is Y^d(S−Y^d−(b−1)). Its trailing degree is d. -/
theorem centralExcess_from_edges (S : Polynomial ℚ) (hS : S.coeff 0 = 0)
    (b d : ℕ) (hb : 2 ≤ b) (hd : 0 < d) :
    ((X^d) * (S-X^d-C ((b:ℚ)-1))).natTrailingDegree = d := by
  let f := S-X^d-C ((b:ℚ)-1)
  have hb' : (b:ℚ) ≠ 1 := by exact_mod_cast (show b ≠ 1 by omega)
  have hz : f.coeff 0 ≠ 0 := by
    simp [f, coeff_X_pow, hS, Ne.symm hd.ne', sub_ne_zero.mpr hb']
    exact sub_ne_zero.mpr hb'.symm
  have hn : f ≠ 0 := fun h => hz (by simp [h])
  change (X^d*f).natTrailingDegree = _
  rw [natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) hn, natTrailingDegree_X_pow,
    natTrailingDegree_eq_zero.mpr (Or.inr hz), add_zero]

private theorem from_top (s t : Data) (hb : s.wings.card = t.wings.card)
    (hd : s.centerDegree = t.centerDegree) (hD : wingDegreeSum s.wings = wingDegreeSum t.wings)
    (hA : s.centerWeight + wingWeightSum s.wings = t.centerWeight + wingWeightSum t.wings)
    (hpool : s.totalPool = t.totalPool) (hI : s.independent = t.independent) :
    s.centerWeight = t.centerWeight ∧ s.centerPool = t.centerPool := by
  have htop := (topLayer s).symm.trans ((show s.independent.coeff (wingDegreeSum s.wings) =
      t.independent.coeff (wingDegreeSum t.wings) by rw [hI, hD]).trans (topLayer t))
  rw [← hb, ← hd, ← hD] at htop
  by_cases he : wingDegreeSum s.wings = s.centerDegree
  · simp only [he, if_true] at htop
    have h1 := congrArg (fun q : Polynomial K => q.coeff 1) htop
    have hb1 : ¬s.wings.card ≤ 1 := by have := s.many; omega
    simp only [coeff_add, coeff_mul_X_pow', if_neg hb1, zero_add, coeff_mul_X,
      mul_coeff_zero, pool_const, coeff_C_zero, one_mul] at h1
    have hc := exponent_injective h1
    have hw : wingWeightSum s.wings = wingWeightSum t.wings := by omega
    have h2 := congrArg (fun q : Polynomial K => q.coeff 2) htop
    have heq (P : Multiset ℕ) (m : ℕ) :
        ((poolPolynomial P * C (z^m)) * X^s.wings.card).coeff 2 =
        if s.wings.card = 2 then z^m else 0 := by
      rw [coeff_mul_X_pow']
      by_cases hk : s.wings.card = 2
      · simp only [hk, le_refl, if_true, Nat.sub_self, mul_coeff_zero, pool_const,
          coeff_C_zero, one_mul]
      · have hl : ¬s.wings.card ≤ 2 := by have := s.many; omega
        simp [hk, hl]
    simp only [coeff_add, heq, coeff_mul_X, coeff_mul_C, hw, hc, add_right_inj] at h2
    have hs := exponentSum_injective (by
      simpa only [← pool_first] using mul_right_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero) h2)
    exact ⟨hc, add_right_cancel (by simpa only [Data.totalPool, hs] using hpool :
      s.centerPool + t.wingPool = t.centerPool + t.wingPool)⟩
  · simp only [if_neg he, add_zero] at htop
    have hp := mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) htop
    have hz := congrArg (Polynomial.eval 0) hp
    simp only [eval_mul, pool_zero, eval_C, one_mul] at hz
    have hw := exponent_injective hz
    have hc : s.centerWeight = t.centerWeight := by omega
    rw [hw] at hp
    have hp' := mul_right_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ RatFunc.X_ne_zero)) hp
    exact ⟨hc, exponentSum_injective (by simpa only [← pool_first] using
      (congrArg (fun p : Polynomial K => p.coeff 1) hp'))⟩

/-- Injection of the centre-split independent polynomial after reading the common
centre excess, joint hub types, and total cluster pool. The proof handles the
overlap of the central term with the all-wing Y-layer, including exactly two wings. -/
theorem recoverProper (s t : Data) (hd : s.centerDegree = t.centerDegree)
    (hhub : s.hubs = t.hubs) (hpool : s.totalPool = t.totalPool)
    (hI : s.independent = t.independent) : s = t := by
  have hb : s.wings.card = t.wings.card := by
    simpa [Data.hubs] using congrArg Multiset.card hhub
  have hdeg : s.centerDegree + wingDegreeSum s.wings =
      t.centerDegree + wingDegreeSum t.wings := by
    simpa only [Data.hubs, wingDegreeSum, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_map, Function.comp_def] using congrArg (fun h : Multiset (ℕ×ℕ) => (h.map Prod.fst).sum) hhub
  have hA : s.centerWeight + wingWeightSum s.wings = t.centerWeight + wingWeightSum t.wings := by
    simpa only [Data.hubs, wingWeightSum, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_map, Function.comp_def] using congrArg (fun h : Multiset (ℕ×ℕ) => (h.map Prod.snd).sum) hhub
  obtain ⟨hc,hp⟩ := from_top s t hb hd (by omega) hA hpool hI
  have hwp : s.wingPool = t.wingPool := add_left_cancel (by
    simpa only [Data.totalPool, hp] using hpool : t.centerPool+s.wingPool=t.centerPool+t.wingPool)
  simp only [Data.independent, hc, hp, hwp, hd, add_left_inj] at hI
  have hw := leafyWingProduct_injective (mul_left_cancel₀ (C_ne_zero.mpr (pool_ne _)) hI)
  cases s
  cases t
  simp_all

end DiameterSix.Proper
