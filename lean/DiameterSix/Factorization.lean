import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Polynomial.Content

/-! Irreducibility and multiplicity-preserving factor recovery for a leafy centre. -/

noncomputable section

namespace DiameterSix.Factorization

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K]

/-- The outer polynomial variable is Y. The coefficient-ring variable is t. -/
def wing (P : K[X]) (u : K) (k : ℕ) : Polynomial (K[X]) :=
  C P + C (X * C u) * X^k

theorem wing_degree (P : K[X]) {u : K} (hu : u ≠ 0) (k : ℕ) :
    (wing P u k).natDegree = k := by
  rw [wing, add_comm, natDegree_add_C, natDegree_C_mul_X_pow]
  exact mul_ne_zero X_ne_zero (C_ne_zero.mpr hu)

private theorem wing_coeff_zero (P : K[X]) (u : K) {k : ℕ} (hk : 0 < k) :
    (wing P u k).coeff 0 = P := by simp [wing, coeff_C_mul_X_pow, hk.ne', Ne.symm hk.ne']

theorem wing_coeff_k (P : K[X]) (u : K) {k : ℕ} (hk : 0 < k) :
    (wing P u k).coeff k = X * C u := by
  simp only [wing, coeff_add, coeff_C, if_neg hk.ne', zero_add, coeff_C_mul_X_pow, if_pos rfl, if_true]

private theorem wing_at_zero (P : K[X]) (hP : P.eval 0 = 1) (u : K) (k : ℕ) :
    (wing P u k).map (evalRingHom 0) = 1 := by simp [wing, hP]

private theorem wing_primitive (P : K[X]) (hP : P.eval 0 = 1) {u : K} (hu : u ≠ 0)
    {k : ℕ} (hk : 0 < k) : (wing P u k).IsPrimitive := by
  intro r hr
  obtain ⟨q,hq⟩ := hr
  have hdiv (j : ℕ) : r ∣ (wing P u k).coeff j :=
    ⟨q.coeff j, by rw [hq, coeff_C_mul]⟩
  have hrP := hdiv 0
  have hrt := hdiv k
  rw [wing_coeff_zero P u hk] at hrP
  rw [wing_coeff_k P u hk] at hrt
  have hcu : IsUnit (C u : K[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu)
  have hrx : r ∣ X := hcu.dvd_mul_right.mp hrt
  rcases (irreducible_X.dvd_iff.mp hrx) with hr | hr
  · exact hr
  · have hz := X_dvd_iff.mp (hr.dvd.trans hrP)
    exact (one_ne_zero (hP.symm.trans ((coeff_zero_eq_eval_zero P).symm.trans hz))).elim

/-- Reducing mod t makes the whole polynomial equal to one. If both factors
had positive Y-degree, both Y-leading coefficients would be divisible by t and
their product by t². The actual leading coefficient t u has t-degree one. -/
theorem wing_irreducible (P : K[X]) (hP : P.eval 0 = 1) {u : K} (hu : u ≠ 0)
    {k : ℕ} (hk : 0 < k) : Irreducible (wing P u k) := by
  have hdeg := wing_degree P hu k
  have hl : (wing P u k).leadingCoeff = X * C u := by
    rw [leadingCoeff, hdeg, wing_coeff_k P u hk]
  have hzn : (X * C u : K[X]) ≠ 0 := mul_ne_zero X_ne_zero (C_ne_zero.mpr hu)
  have primitive := wing_primitive P hP hu hk
  refine ⟨fun h => hk.ne' (hdeg.symm.trans (natDegree_eq_zero_of_isUnit h)), ?_⟩
  intro f g hfg
  have unitOfConstant (Q : Polynomial (K[X])) (hdiv : Q ∣ wing P u k)
      (hd : Q.natDegree = 0) : IsUnit Q := by
    have he := eq_C_of_natDegree_eq_zero hd
    rw [he] at hdiv ⊢
    exact isUnit_C.mpr (primitive _ hdiv)
  by_cases hf : f.natDegree = 0
  · exact Or.inl (unitOfConstant f ⟨g, hfg⟩ hf)
  by_cases hg : g.natDegree = 0
  · exact Or.inr (unitOfConstant g ⟨f, hfg.trans (mul_comm f g)⟩ hg)
  have hev := wing_at_zero P hP u k
  rw [hfg, Polynomial.map_mul] at hev
  have huProd : IsUnit (f.map (evalRingHom 0) * g.map (evalRingHom 0)) := by rw [hev]; exact isUnit_one
  obtain ⟨uf, ug⟩ := IsUnit.mul_iff.mp huProd
  have drop (Q : Polynomial (K[X])) (hq : Q.natDegree ≠ 0)
      (hc : IsUnit (Q.map (evalRingHom 0))) : (X : K[X]) ∣ Q.leadingCoeff := by
    have hzero := coeff_eq_zero_of_natDegree_lt (n := Q.natDegree) (p := Q.map (evalRingHom 0))
      (show (Q.map (evalRingHom 0)).natDegree < Q.natDegree by
        rw [natDegree_eq_zero_of_isUnit hc]; exact Nat.pos_of_ne_zero hq)
    apply X_dvd_iff.mpr
    rw [coeff_map] at hzero
    change (Q.coeff Q.natDegree).eval 0 = 0 at hzero
    exact (coeff_zero_eq_eval_zero _).trans hzero
  have hr := mul_dvd_mul (drop f hf uf) (drop g hg ug)
  rw [← leadingCoeff_mul, ← hfg, hl] at hr
  have hd := natDegree_le_of_dvd hr hzn
  have hbad : (2 : ℕ) ≤ 1 := by
    simpa only [natDegree_mul X_ne_zero X_ne_zero,
      natDegree_mul X_ne_zero (C_ne_zero.mpr hu), natDegree_X, natDegree_C, add_zero] using hd
  omega

private theorem normalized_associates_eq {f g : Polynomial (K[X])}
    (hf : f.map (evalRingHom 0) = 1) (hg : g.map (evalRingHom 0) = 1)
    (h : Associated f g) : f = g := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨c,hc,he⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨a,_,ha⟩ := Polynomial.isUnit_iff.mp hc
  rw [← he, ← ha] at hu
  have hh := congrArg (Polynomial.map (evalRingHom 0)) hu
  rw [Polynomial.map_mul, hf, hg, one_mul, map_C] at hh
  change C ((C a).eval 0) = (1 : K[X]) at hh
  rw [eval_C] at hh
  have hone : a = 1 := C_injective (by simpa only [map_one] using hh : C a = C 1)
  simpa only [hone, map_one, mul_one] using hu

structure WingData where
  weight : ℕ
  clusterOrders : Multiset ℕ
  nonempty : 0 < clusterOrders.card

/-- Each marked cluster of order q contributes 1+t x^q. -/
def poolPolynomial (s : Multiset ℕ) : Polynomial (RatFunc ℚ) :=
  (s.map (fun q => 1 + monomial 1 (RatFunc.X ^ q))).prod

private theorem pool_cons (q : ℕ) (s : Multiset ℕ) :
    poolPolynomial (q ::ₘ s) = (1 + monomial 1 (RatFunc.X ^ q)) * poolPolynomial s := by
  simp only [poolPolynomial, Multiset.map_cons, Multiset.prod_cons]

theorem pool_zero (s : Multiset ℕ) : (poolPolynomial s).eval 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [poolPolynomial, coeff_one]
  | cons q s ih => simp [pool_cons, ih, eval_monomial]

theorem pool_first (s : Multiset ℕ) :
    (poolPolynomial s).coeff 1 = (s.map (fun q => (RatFunc.X : RatFunc ℚ) ^ q)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [poolPolynomial, coeff_one]
  | cons q s ih =>
    have hs := pool_zero s
    rw [← coeff_zero_eq_eval_zero] at hs
    rw [pool_cons, mul_coeff_one, ih, hs]
    simp [coeff_monomial, coeff_one, add_comm]

theorem exponentSum_injective :
    Function.Injective (fun s : Multiset ℕ => (s.map (fun q => (RatFunc.X : RatFunc ℚ) ^ q)).sum) := by
  intro s s' h
  have hp : (s.map (fun j => (X : Polynomial ℚ)^j)).sum =
      (s'.map (fun j => (X : Polynomial ℚ)^j)).sum :=
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) (by
      simpa only [map_multiset_sum, Multiset.map_map, Function.comp_def, map_pow,
        RatFunc.algebraMap_X] using h)
  have hc (t : Multiset ℕ) (i : ℕ) :
      ((t.map (fun j => (X : Polynomial ℚ)^j)).sum).coeff i = (t.count i : ℚ) := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons j t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, coeff_add, coeff_X_pow, ih, Multiset.count_cons]
      by_cases hij : i = j <;> simp [hij, add_comm]
  apply Multiset.ext.mpr
  intro i
  have he := congrArg (fun f : Polynomial ℚ => f.coeff i) hp
  simp only [hc] at he
  exact_mod_cast he

/-- The actual factor in the independent-set or corrected three-colour product. -/
def WingData.factor (d : WingData) : Polynomial (Polynomial (RatFunc ℚ)) :=
  wing (poolPolynomial d.clusterOrders) (RatFunc.X ^ d.weight) d.clusterOrders.card

theorem WingData.factor_irreducible (d : WingData) : Irreducible d.factor :=
  wing_irreducible _ (pool_zero _) (pow_ne_zero _ RatFunc.X_ne_zero) d.nonempty

private theorem factor_injective : Function.Injective WingData.factor := by
  intro a b hab
  have grade (v : WingData) : v.factor.natDegree = v.clusterOrders.card :=
    wing_degree _ (u := (RatFunc.X : RatFunc ℚ)^v.weight) (pow_ne_zero _ RatFunc.X_ne_zero) _
  have hcard := (grade a).symm.trans ((congrArg natDegree hab).trans (grade b))
  have hP := congrArg (fun f : Polynomial (Polynomial (RatFunc ℚ)) => f.coeff 0) hab
  simp only [WingData.factor, wing_coeff_zero _ _ a.nonempty, wing_coeff_zero _ _ b.nonempty] at hP
  have hs := congrArg (fun f : Polynomial (RatFunc ℚ) => f.coeff 1) hP
  simp only [pool_first] at hs
  have ho := exponentSum_injective hs
  have hW := congrArg (fun f : Polynomial (Polynomial (RatFunc ℚ)) => f.coeff b.clusterOrders.card) hab
  simp only [WingData.factor, hcard, wing_coeff_k _ _ b.nonempty] at hW
  have hu := C_injective (mul_left_cancel₀ X_ne_zero hW)
  have hpow : (X : Polynomial ℚ)^a.weight = X^b.weight :=
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) (by simpa only [map_pow, RatFunc.algebraMap_X] using hu)
  have hw : a.weight = b.weight := by simpa using congrArg natDegree hpow
  cases a
  cases b
  simp_all

/-- Unique factorization followed by the normalization at t=0 recovers each
wing and its multiplicity from their unlabelled product. -/
theorem leafyWingProduct_injective :
    Function.Injective (fun s : Multiset WingData => (s.map WingData.factor).prod) := by
  intro s t h
  have irr (v : Multiset WingData) (p) (hp : p ∈ v.map WingData.factor) : Irreducible p := by
    obtain ⟨d,_,rfl⟩ := Multiset.mem_map.mp hp
    exact d.factor_irreducible
  have hprod : (s.map WingData.factor).prod = (t.map WingData.factor).prod := h
  have hr := UniqueFactorizationMonoid.factors_unique (irr s) (irr t)
    (by simpa only [hprod] using Associated.refl ((t.map WingData.factor).prod))
  have hmk := Associates.rel_associated_iff_map_eq_map.mp hr
  rw [Multiset.map_map, Multiset.map_map] at hmk
  apply Multiset.map_injective (f := fun d => Associates.mk (WingData.factor d)) _ hmk
  intro a b he
  apply factor_injective
  exact normalized_associates_eq (wing_at_zero _ (pool_zero _) _ _)
    (wing_at_zero _ (pool_zero _) _ _) (Associates.mk_eq_mk_iff_associated.mp he)

end DiameterSix.Factorization
