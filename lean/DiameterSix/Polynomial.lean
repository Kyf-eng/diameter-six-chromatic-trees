import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The local two-colour measurement and its decoding, including multiplicities. -/

noncomputable section

namespace DiameterSix

open Polynomial
open scoped BigOperators Polynomial

section Operator

variable {K : Type*} [Field K]

/-- Translation uses composition in the polynomial ring, over fields of any characteristic. -/
def twoColourOperator (A D : K[X]) (lam delta : K) (Q : K[X]) : K[X] :=
  A * Q - C lam * D * Q.comp (X - C delta)

/-- Equality of the two products forces equality of their leading coefficients.
The equal-degree hypothesis used for triangular inversion is unnecessary for injectivity. -/
theorem twoColourOperator_injective {A D : K[X]} (hA : A.Monic) (hD : D.Monic)
    {lam : K} (hlam : lam ≠ 1) (delta : K) :
    Function.Injective (twoColourOperator A D lam delta) := by
  intro P Q h
  have hz : A * (P - Q) - C lam * D * (P - Q).comp (X - C delta) = 0 := by
    rw [sub_comp, mul_sub, mul_sub, sub_sub_sub_comm]
    exact sub_eq_zero.mpr h
  have hc := congrArg Polynomial.leadingCoeff (sub_eq_zero.mp hz)
  have hx : (X - C delta).natDegree ≠ 0 := by rw [natDegree_X_sub_C]; exact one_ne_zero
  simp only [leadingCoeff_mul, hA.leadingCoeff, hD.leadingCoeff, leadingCoeff_C,
    leadingCoeff_comp hx, leadingCoeff_X_sub_C, one_pow, one_mul, mul_one] at hc
  by_contra hpq
  have hn : (P - Q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hpq)
  exact hlam (mul_right_cancel₀ hn (show lam * (P - Q).leadingCoeff =
    1 * (P - Q).leadingCoeff by simpa only [one_mul] using hc.symm))

/-- The polynomial whose roots are the encoded wings of one type. -/
def wingPolynomial (w : Multiset K) : K[X] :=
  (w.map (fun a => X - C a)).prod

/-- Even when some roots coincide, a local measurement determines their multiset.
The two known lists are allowed to have arbitrary cardinalities. -/
theorem twoColourWings_injective (knownLeft knownRight : Multiset K)
    {lam : K} (hlam : lam ≠ 1) (delta : K) :
    Function.Injective (fun w : Multiset K =>
      twoColourOperator (wingPolynomial knownLeft) (wingPolynomial knownRight)
        lam delta (wingPolynomial w)) := by
  intro w w' h
  have hp := twoColourOperator_injective (monic_multisetProd_X_sub_C knownLeft)
    (monic_multisetProd_X_sub_C knownRight) hlam delta h
  simpa only [wingPolynomial, roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hp

private theorem wingPolynomial_add (s t : Multiset K) :
    wingPolynomial (s + t) = wingPolynomial s * wingPolynomial t := by simp [wingPolynomial]

private theorem wingPolynomial_shift (s : Multiset K) (d : K) :
    (wingPolynomial s).comp (X - C d) = wingPolynomial (s.map (fun a => a + d)) := by
  have cons (b : K) (u : Multiset K) :
      wingPolynomial (b ::ₘ u) = (X - C b) * wingPolynomial u := by simp [wingPolynomial]
  induction s using Multiset.induction_on with
  | empty => simp [wingPolynomial]
  | cons a s ih =>
    simp only [Multiset.map_cons, cons, mul_comp, sub_comp, X_comp, C_comp, ih, map_add]
    congr 1
    abel

end Operator

/-- After writing z=y^k and x=ζ/y^a, an additional type (m,e) vanishes at the
same place exactly when it has the same slope and m is a multiple of k. -/
theorem slope_source_iff {F : Type*} [Field F] {k : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ k) (a m e : ℕ) :
    (RatFunc.C ζ / RatFunc.X ^ a : RatFunc F) ^ m * (RatFunc.X ^ k) ^ e = 1 ↔
      k * e = a * m ∧ k ∣ m := by
  have monomial (c : F) (i j : ℕ) :
      RatFunc.C c * (RatFunc.X : RatFunc F) ^ i = RatFunc.X ^ j ↔ i = j ∧ c = 1 := by
    constructor
    · intro h
      have hp : C c * X ^ i = (X : F[X]) ^ j :=
        IsFractionRing.injective (Polynomial F) (RatFunc F)
          (by simpa only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h)
      have hc : c = 1 := by simpa [leadingCoeff_mul] using congrArg leadingCoeff hp
      exact ⟨by simpa [hc] using congrArg natDegree hp, hc⟩
    · rintro ⟨rfl, rfl⟩
      simp
  rw [div_pow, div_mul_eq_mul_div,
    div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ RatFunc.X_ne_zero)),
    ← map_pow, ← pow_mul, ← pow_mul, monomial, hζ.pow_eq_one_iff_dvd]

section InitialLayer

variable {R : Type*} [CommRing R]

private theorem splitVanishingFactors (s : Multiset (PowerSeries R))
    (hz : ∀ f ∈ s, PowerSeries.constantCoeff R f = 0) :
    ∃ g : PowerSeries R, s.prod = g * PowerSeries.X ^ s.card ∧
      PowerSeries.constantCoeff R g = (s.map (fun f => PowerSeries.coeff R 1 f)).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | cons f s ih =>
    have hf := hz f (Multiset.mem_cons_self f s)
    obtain ⟨g, hg, hcoeff⟩ := ih (fun u hu => hz u (Multiset.mem_cons_of_mem hu))
    let g₁ := PowerSeries.mk fun j => PowerSeries.coeff R (j+1) f
    have hf' : f = g₁ * PowerSeries.X := by simpa only [hf, map_zero, add_zero]
      using PowerSeries.eq_shift_mul_X_add_const f
    refine ⟨g₁ * g, ?_, ?_⟩
    · rw [Multiset.prod_cons, Multiset.card_cons, pow_succ, hg, hf']
      ac_rfl
    · rw [map_mul, hcoeff, Multiset.map_cons, Multiset.prod_cons]
      congr 1

/-- Extraction with any number of simultaneous zero factors. All other factors can
be combined in the background series; only its constant coefficient contributes. -/
theorem firstProductLayer (background : PowerSeries R) (s : Multiset (PowerSeries R))
    (hz : ∀ f ∈ s, PowerSeries.constantCoeff R f = 0) :
    PowerSeries.coeff R s.card (background * s.prod) =
      PowerSeries.constantCoeff R background * (s.map (fun f => PowerSeries.coeff R 1 f)).prod := by
  obtain ⟨g, hg, hc⟩ := splitVanishingFactors s hz
  rw [hg, ← mul_assoc]
  simpa only [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hc]
    using PowerSeries.coeff_mul_X_pow (background * g) s.card 0

/-- One cluster ratio is specified by its denominator-cleared identity, with
b = z^h/(1-z^h). Both coefficients follow even over a coefficient ring. -/
theorem clusterRatioFirst (eta W : PowerSeries R) (b : R)
    (hratio : W * (1 + PowerSeries.X * PowerSeries.C R b) =
      1 + PowerSeries.X * eta * PowerSeries.C R b) :
    PowerSeries.constantCoeff R W = 1 ∧
      PowerSeries.coeff R 1 W = (PowerSeries.constantCoeff R eta - 1) * b := by
  have h0 : PowerSeries.constantCoeff R W = 1 := by
    simpa using congrArg (PowerSeries.constantCoeff R) hratio
  refine ⟨h0, ?_⟩
  have h1 := congrArg (PowerSeries.coeff R 1) hratio
  simp [PowerSeries.coeff_one_mul, PowerSeries.coeff_C, h0] at h1
  rw [sub_mul, one_mul, eq_sub_iff_add_eq]
  simpa [mul_comm] using h1

private theorem unitProductFirst (s : Multiset (PowerSeries R))
    (h : ∀ f ∈ s, PowerSeries.constantCoeff R f = 1) :
    PowerSeries.constantCoeff R s.prod = 1 ∧
    PowerSeries.coeff R 1 s.prod = (s.map (fun f => PowerSeries.coeff R 1 f)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons f s ih =>
    have hf := h f (Multiset.mem_cons_self f s)
    obtain ⟨hs0, hs1⟩ := ih (fun g hg => h g (Multiset.mem_cons_of_mem hg))
    simp [PowerSeries.coeff_one_mul, hf, hs0, hs1]

/-- Aggregation of the ratios of all individual clusters in a wing. -/
theorem wingRatioFirst (s : Multiset R) (eta : PowerSeries R) (w : R → PowerSeries R)
    (hw : ∀ b ∈ s, w b * (1 + PowerSeries.X * PowerSeries.C R b) =
      1 + PowerSeries.X * eta * PowerSeries.C R b) :
    PowerSeries.constantCoeff R (s.map w).prod = 1 ∧
      PowerSeries.coeff R 1 (s.map w).prod =
        (PowerSeries.constantCoeff R eta - 1) * s.sum := by
  have h0 (f) (hf : f ∈ s.map w) : PowerSeries.constantCoeff R f = 1 := by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hf
    exact (clusterRatioFirst eta _ b (hw b hb)).1
  obtain ⟨hp, h1⟩ := unitProductFirst _ h0
  refine ⟨hp, ?_⟩
  rw [h1, Multiset.map_map]
  trans (s.map (fun b => (PowerSeries.constantCoeff R eta - 1) * b)).sum
  · congr 1
    apply Multiset.map_congr rfl
    intro b hb
    exact (clusterRatioFirst eta _ b (hw b hb)).2
  · rw [Multiset.sum_map_mul_left, Multiset.map_id']

private theorem unitPowerFirst (g : PowerSeries R) (hg : PowerSeries.constantCoeff R g = 1)
    (k : ℕ) : PowerSeries.coeff R 1 (g ^ k) = (k : R) * PowerSeries.coeff R 1 g := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, PowerSeries.coeff_one_mul, hg, ih, Nat.cast_succ, add_mul]

/-- The first coefficient of either vanishing colour factor after x=x_* (1+c t).
Set A=1 for the first product, or A=eta for the second. -/
theorem resonantWingFirst (A W : PowerSeries R) (c : R) (k : ℕ)
    (hW : PowerSeries.constantCoeff R W = 1) :
    let f := 1 - (1 - PowerSeries.X * A) * (1 + PowerSeries.X * PowerSeries.C R c)^k * W
    PowerSeries.constantCoeff R f = 0 ∧
    PowerSeries.coeff R 1 f = PowerSeries.constantCoeff R A - (k : R) * c -
      PowerSeries.coeff R 1 W := by
  have hg : PowerSeries.constantCoeff R (1 + PowerSeries.X * PowerSeries.C R c) = 1 := by simp
  dsimp only
  constructor
  · simp [hW]
  · simp [PowerSeries.coeff_one_mul, unitPowerFirst _ hg, PowerSeries.coeff_C, hW]
    abel

end InitialLayer

section Measurement

variable {K α : Type*} [Field K]

private theorem factoredProductLayer (s : Multiset α) (bg : PowerSeries K[X])
    (f : α → PowerSeries K[X]) (scale root : α → K)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff K[X] (f i) = 0 ∧
      PowerSeries.coeff K[X] 1 (f i) = C (scale i) * (X - C (root i))) :
    PowerSeries.coeff K[X] s.card (bg * (s.map f).prod) =
      PowerSeries.constantCoeff K[X] bg * C ((s.map scale).prod) *
      wingPolynomial (s.map root) := by
  have hz (g) (hg : g ∈ s.map f) : PowerSeries.constantCoeff K[X] g = 0 := by
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hg
    exact (hf i hi).1
  have h := firstProductLayer bg (s.map f) hz
  rw [Multiset.card_map, Multiset.map_map] at h
  rw [h, mul_assoc]
  congr 1
  trans (s.map (fun i => C (scale i) * (X - C (root i)))).prod
  · congr 1
    apply Multiset.map_congr rfl
    exact fun i hi => (hf i hi).2
  · simp only [Multiset.prod_map_mul, map_multiset_prod, wingPolynomial, Multiset.map_map,
      Function.comp_def]

/-- Coefficient extraction from the difference of the two products gives the actual
twisted translation operator. Common nonzero scale factors may then be cancelled.
The root partition records known larger multiples and the uniformly shifted unknown type. -/
theorem twoColourTaylorLayer (s : Multiset α) (bgLeft bgRight : PowerSeries K[X])
    (left right : α → PowerSeries K[X]) (scale rootLeft rootRight : α → K)
    (knownLeft knownRight unknown : Multiset K) (lam delta : K)
    (hLeft : ∀ i ∈ s, PowerSeries.constantCoeff K[X] (left i) = 0 ∧
      PowerSeries.coeff K[X] 1 (left i) = C (scale i) * (X - C (rootLeft i)))
    (hRight : ∀ i ∈ s, PowerSeries.constantCoeff K[X] (right i) = 0 ∧
      PowerSeries.coeff K[X] 1 (right i) = C (scale i) * (X - C (rootRight i)))
    (hL : s.map rootLeft = knownLeft + unknown)
    (hR : s.map rootRight = knownRight + unknown.map (fun a => a + delta))
    (hbg : PowerSeries.constantCoeff K[X] bgRight = C lam * PowerSeries.constantCoeff K[X] bgLeft) :
    PowerSeries.coeff K[X] s.card (bgLeft * (s.map left).prod - bgRight * (s.map right).prod) =
      PowerSeries.constantCoeff K[X] bgLeft * C ((s.map scale).prod) *
        twoColourOperator (wingPolynomial knownLeft) (wingPolynomial knownRight) lam delta
          (wingPolynomial unknown) := by
  rw [map_sub, factoredProductLayer s bgLeft left scale rootLeft hLeft,
    factoredProductLayer s bgRight right scale rootRight hRight, hL, hR,
    wingPolynomial_add, wingPolynomial_add, ← wingPolynomial_shift, hbg, twoColourOperator]
  ring

end Measurement

/-- A cluster with j+1 terminal leaves contributes z^(j+1)/(1-z^(j+1)).
Its coefficient of degree n>0 is the indicator that j+1 divides n. A pool is
specified by its multiplicity function (the argument j corresponds to a j+2 vertex star). -/
def clusterProfile (m : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range n, if j + 1 ∣ n then (m j : ℚ) else 0

/-- The coefficient of degree n+1 identifies the multiplicity of the n+2 vertex star
after the smaller orders have been recovered. -/
theorem clusterProfile_injective : Function.Injective clusterProfile := by
  intro m m' h
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := congrArg (PowerSeries.coeff ℚ (n + 1)) h
    simp only [clusterProfile, PowerSeries.coeff_mk, Finset.sum_range_succ,
      dvd_refl, if_true] at hc
    have hprev : (∑ j ∈ Finset.range n, if j + 1 ∣ n + 1 then (m j : ℚ) else 0) =
        (∑ j ∈ Finset.range n, if j + 1 ∣ n + 1 then (m' j : ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j (Finset.mem_range.mp hj)]
    rw [hprev] at hc
    exact_mod_cast add_left_cancel hc

private theorem clusterProfile_add (m m' : ℕ → ℕ) :
    clusterProfile (fun j => m j + m' j) = clusterProfile m + clusterProfile m' := by
  apply PowerSeries.ext
  intro n
  simp only [clusterProfile, map_add, PowerSeries.coeff_mk, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i + 1 ∣ n <;> simp [h]

private def clusterTerm (j : ℕ) : PowerSeries ℚ :=
  clusterProfile (fun i => if i = j then 1 else 0)

private theorem coeff_clusterTerm (j n : ℕ) :
    PowerSeries.coeff ℚ n (clusterTerm j) = if n ≠ 0 ∧ j + 1 ∣ n then 1 else 0 := by
  rw [clusterTerm, clusterProfile, PowerSeries.coeff_mk]
  trans ∑ i ∈ Finset.range n, if i = j then (if i + 1 ∣ n then (1 : ℚ) else 0) else 0
  · apply Finset.sum_congr rfl
    intro i hi
    by_cases hij : i = j <;> by_cases hd : i + 1 ∣ n <;> simp_all
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  by_cases hd : j + 1 ∣ n
  · by_cases hn : n = 0
    · simp [hn]
    · have hj : j < n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
      simp [hn, hj, hd]
  · simp [hd]

/-- The coefficient definition is exactly the rational summand after clearing
its denominator, also at degrees zero and j+1. -/
private theorem clusterTerm_mul (j : ℕ) :
    clusterTerm j * (1 - PowerSeries.X ^ (j+1)) = PowerSeries.X ^ (j+1) := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow,
    coeff_clusterTerm, coeff_clusterTerm]
  by_cases hl : n < j + 1
  · have hc : ¬ (n ≠ 0 ∧ j + 1 ∣ n) :=
      fun ⟨hn, hd⟩ => (not_le.mpr hl) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
    simp [hc, not_le.mpr hl, hl.ne]
  have hjle : j + 1 ≤ n := Nat.le_of_not_gt hl
  by_cases he : n = j + 1
  · subst n
    simp
  have hnn : n ≠ 0 := by omega
  have hdiff : n - (j + 1) ≠ 0 := by omega
  have hd : j + 1 ∣ n - (j + 1) ↔ j + 1 ∣ n :=
    Nat.dvd_sub_iff_left hjle (dvd_refl _)
  simp [he, hjle, hnn, hdiff, hd]

private theorem profile_eq_terms (s : Multiset ℕ) :
    clusterProfile (fun i => s.count i) = (s.map clusterTerm).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    apply PowerSeries.ext
    intro n
    simp [clusterProfile]
  | cons j s ih =>
    simp only [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons]
    rw [clusterProfile_add, ih, add_comm]
    rfl

/-- The exact rational function used by a single wing in the two-colour projection.
Each entry is its cluster order minus two, hence every exponent is positive. -/
def wingPoolSignature (s : Multiset ℕ) : RatFunc ℚ :=
  (s.map (fun j => RatFunc.X ^ (j+1) / (1 - RatFunc.X ^ (j+1)))).sum

private theorem signature_expansion (s : Multiset ℕ) :
    RatFunc.coeAlgHom ℚ (wingPoolSignature s) =
    HahnSeries.ofPowerSeries ℤ ℚ (clusterProfile (fun j => s.count j)) := by
  rw [profile_eq_terms, wingPoolSignature, map_multiset_sum, map_multiset_sum,
    Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro j hj
  change RatFunc.coeAlgHom ℚ (RatFunc.X ^ (j+1) / (1 - RatFunc.X ^ (j+1))) =
    HahnSeries.ofPowerSeries ℤ ℚ (clusterTerm j)
  let e := HahnSeries.ofPowerSeries ℤ ℚ
  have hx : RatFunc.coeAlgHom ℚ RatFunc.X = e PowerSeries.X := by
    rw [RatFunc.coe_apply, RatFunc.coe_X, HahnSeries.ofPowerSeries_X]
  rw [map_div₀, map_sub, map_one, map_pow, hx]
  have hden : 1 - (e PowerSeries.X) ^ (j+1) ≠ 0 := by
    intro h
    have hor : (1 - PowerSeries.X ^ (j+1) : PowerSeries ℚ) = 0 :=
      HahnSeries.ofPowerSeries_injective (by simpa only [map_sub, map_one, map_pow, map_zero]
        using h : e (1 - PowerSeries.X ^ (j+1)) = e 0)
    have hh := congrArg (PowerSeries.constantCoeff ℚ) hor
    simp at hh
  apply Eq.symm
  apply (eq_div_iff hden).2
  simpa only [map_mul, map_sub, map_one, map_pow] using congrArg e (clusterTerm_mul j)

/-- Equality of the rational signatures determines the full multiset of star orders. -/
theorem wingPoolSignature_injective : Function.Injective wingPoolSignature := by
  intro s s' h
  have hh := congrArg (RatFunc.coeAlgHom ℚ) h
  rw [signature_expansion, signature_expansion] at hh
  have he := clusterProfile_injective (HahnSeries.ofPowerSeries_injective hh)
  exact Multiset.ext.mpr (fun i => congrFun he i)

/-- The first-order root attached to a cluster profile is an injective affine coordinate. -/
theorem wingRoot_injective {K : Type*} [Field K] {k eta : K}
    (hk : k ≠ 0) (heta : eta ≠ 1) :
    Function.Injective (fun b : K => (1 - (eta - 1) * b) / k) := by
  intro b b' h
  have hmul : (eta - 1) * b = (eta - 1) * b' :=
    sub_right_inj.mp ((div_left_inj' hk).mp h)
  exact mul_left_cancel₀ (sub_ne_zero.mpr heta) hmul

/-- Decoding a whole repeated type after the higher-multiple factors have been supplied.
An injective embedding of rational power series into the coefficient field accommodates
the fractional powers and roots of unity used when choosing a slope. -/
theorem recoverWingProfiles {K : Type*} [Field K] (embed : PowerSeries ℚ → K)
    (he : Function.Injective embed) (knownLeft knownRight : Multiset K)
    {k eta lam : K} (hk : k ≠ 0) (heta : eta ≠ 1) (hlam : lam ≠ 1) (delta : K) :
    Function.Injective (fun pools : Multiset (ℕ → ℕ) =>
      twoColourOperator (wingPolynomial knownLeft) (wingPolynomial knownRight) lam delta
        (wingPolynomial (pools.map (fun m => (1 - (eta - 1) * embed (clusterProfile m)) / k)))) := by
  apply (twoColourWings_injective knownLeft knownRight hlam delta).comp
  exact Multiset.map_injective ((wingRoot_injective hk heta).comp (he.comp clusterProfile_injective))

/-- The two-colour measurement determines all actual star pools of the chosen type.
The coefficient field may be any extension containing the rational-function field. -/
theorem recoverWingPools {K : Type*} [Field K] (embed : RatFunc ℚ →+* K)
    (knownLeft knownRight : Multiset K) {k eta lam : K}
    (hk : k ≠ 0) (heta : eta ≠ 1) (hlam : lam ≠ 1) (delta : K) :
    Function.Injective (fun pools : Multiset (Multiset ℕ) =>
      twoColourOperator (wingPolynomial knownLeft) (wingPolynomial knownRight) lam delta
        (wingPolynomial (pools.map (fun p => (1 - (eta - 1) * embed (wingPoolSignature p)) / k)))) := by
  apply (twoColourWings_injective knownLeft knownRight hlam delta).comp
  exact Multiset.map_injective
    ((wingRoot_injective hk heta).comp (embed.injective.comp wingPoolSignature_injective))

private theorem parameter_pow_ne_one {K : Type*} [Field K] (embed : RatFunc ℚ →+* K)
    {m : ℕ} (hm : 0 < m) : (embed RatFunc.X) ^ m ≠ 1 := by
  intro h
  have hrat : (RatFunc.X : RatFunc ℚ) ^ m = 1 :=
    embed.injective (by simpa only [map_pow, map_one] using h)
  have hpol : (X : Polynomial ℚ) ^ m = 1 :=
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
      (by simpa only [map_pow, RatFunc.algebraMap_X, map_one] using hrat)
  have hd := congrArg Polynomial.natDegree hpol
  simp at hd
  omega

/-- At the slope of a leafy wing and a bare centre, the two required nonvanishing
conditions follow from the positive leaf count a and positive central excess d.
The preceding extraction from the ordinary cut polynomial must supply the two known
products and the normalized local measurement. -/
theorem recoverAtLeafySlope {K : Type*} [Field K] [CharZero K] (embed : RatFunc ℚ →+* K)
    (knownLeft knownRight : Multiset K) {k a d : ℕ} (hk : 0 < k) (ha : 0 < a) (hd : 0 < d)
    (x : K) (hres : x ^ k * (embed RatFunc.X) ^ a = 1) :
    let eta := embed RatFunc.X / x
    Function.Injective (fun pools : Multiset (Multiset ℕ) =>
      twoColourOperator (wingPolynomial knownLeft) (wingPolynomial knownRight)
        (x ^ d) ((eta - 1) / k)
        (wingPolynomial (pools.map (fun p => (1 - (eta - 1) * embed (wingPoolSignature p)) / k)))) := by
  let z := embed RatFunc.X
  have hx : x ≠ 0 := by
    rintro rfl
    simp only [zero_pow hk.ne', zero_mul, zero_ne_one] at hres
  have heta : z / x ≠ 1 := by
    intro he
    have hzx : z = x := (div_eq_one_iff_eq hx).mp he
    apply parameter_pow_ne_one embed (show 0 < k + a by omega)
    change z ^ (k + a) = 1
    rw [pow_add, hzx]
    simpa only [← hzx] using (show x ^ k * z ^ a = 1 from hres)
  have hlam : x ^ d ≠ 1 := by
    intro hl
    have hxpow : (x ^ k) ^ d = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hl, one_pow]
    have hp := congrArg (fun y : K => y ^ d) hres
    apply parameter_pow_ne_one embed (Nat.mul_pos ha hd)
    simpa only [mul_pow, hxpow, one_mul, ← pow_mul, one_pow] using hp
  exact recoverWingPools embed knownLeft knownRight (Nat.cast_ne_zero.mpr hk.ne')
    heta hlam ((z / x - 1) / k)

end DiameterSix
