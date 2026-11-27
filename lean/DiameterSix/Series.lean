import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The last elementary symmetric function in the bare-wing argument

We implement substitution in rational formal power series coefficient by coefficient.
At each precision the product of truncated one-variable factors is a genuine
symmetric polynomial. The fundamental theorem produces its polynomial in the
elementary symmetric functions. This finite construction avoids topological limits
or formal division by a difference of two elements of the maximal ideal.
-/

namespace DiameterSix.Series

open Finset
open scoped BigOperators
noncomputable section

abbrev PS := PowerSeries ℚ

/-- Partial substitution allowing the outer coefficients themselves to be series. -/
def partialSubst (a : ℕ → PS) (x : PS) (n : ℕ) : PS :=
  ∑ j ∈ range n, a j * x ^ j

/-- The coefficient of index m uses only the powers through m. -/
def substitute (a : ℕ → PS) (x : PS) : PS :=
  PowerSeries.mk fun m => PowerSeries.coeff ℚ m (partialSubst a x (m + 1))

/-- At an argument with zero constant coefficient this is substitution to every precision. -/
theorem substitute_mod (a : ℕ → PS) {x : PS} (hx : PowerSeries.constantCoeff ℚ x = 0)
    (n : ℕ) : (PowerSeries.X : PS) ^ n ∣ substitute a x - partialSubst a x n := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro m hm
  rw [map_sub, sub_eq_zero, substitute, PowerSeries.coeff_mk]
  symm
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hd : (PowerSeries.X : PS) ^ j ∣ a j * x ^ j :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hx) j) _
    have hc := PowerSeries.X_pow_dvd_iff.mp hd m (by omega)
    simpa [partialSubst, Finset.sum_range_succ, map_add, hc] using ih

private theorem dvd_mul_difference {R : Type*} [CommRing R] {p a b c d : R}
    (hab : p ∣ a - b) (hcd : p ∣ c - d) : p ∣ a * c - b * d := by
  rw [show a * c - b * d = (a-b) * c + b * (c-d) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hab _) (dvd_mul_of_dvd_right hcd _)

private theorem dvd_prod_difference {R ι : Type*} [CommRing R] {p : R}
    (s : Finset ι) (a b : ι → R) (h : ∀ i, p ∣ a i - b i) :
    p ∣ (∏ i ∈ s, a i) - ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using dvd_mul_difference (h i) ih

/-- The finite divided difference may have any constant term.
The multiplier obtained after factoring the observation still has constant term one. -/
theorem cancel_at_precision {E E' U U' : PS} (n : ℕ)
    (hE' : PowerSeries.constantCoeff ℚ E' = 0) (hU : PowerSeries.constantCoeff ℚ U = 1)
    (hD : E - E' ∣ U - U') (hObs : (PowerSeries.X : PS)^n ∣ E * U - E' * U') :
    (PowerSeries.X : PS)^n ∣ E - E' := by
  obtain ⟨D, hD⟩ := hD
  have hid : E * U - E' * U' = (E - E') * (U + E' * D) := by
    linear_combination E' * hD
  have hu : IsUnit (U + E' * D) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hU, hE'])
  rw [hid] at hObs
  exact hu.dvd_mul_right.mp hObs

private theorem eval_mul_agree {d E E' S S' U U' : PS}
    (h : E * S = E' * S') (hu : d ∣ S - U) (hu' : d ∣ S' - U') :
    d ∣ E * U - E' * U' := by
  have h1 := dvd_mul_of_dvd_right hu E
  have h2 := dvd_mul_of_dvd_right hu' E'
  convert dvd_sub h2 h1 using 1
  linear_combination h

private theorem eq_of_all_precisions {E E' : PS}
    (h : ∀ m : ℕ, (PowerSeries.X : PS) ^ (m + 1) ∣ E - E') : E = E' := by
  apply PowerSeries.ext
  intro m
  exact sub_eq_zero.mp (by simpa only [map_sub] using
    (PowerSeries.X_pow_dvd_iff.mp (h m) m (Nat.lt_succ_self m)))

private theorem constantCoeff_partial (a : ℕ → PS) {x : PS}
    (hx : PowerSeries.constantCoeff ℚ x = 0) (n : ℕ) :
    PowerSeries.constantCoeff ℚ (partialSubst a x (n+1)) = PowerSeries.constantCoeff ℚ (a 0) := by
  induction n with
  | zero => simp [partialSubst]
  | succ n ih =>
    simpa [partialSubst, Finset.sum_range_succ, hx] using ih

/-- The map sending E to E V(E) on the maximal ideal is injective if V(0) has
constant coefficient one. The coefficients of V can encode fixed lower moments. -/
theorem mul_substitute_injective (a : ℕ → PS) (ha : PowerSeries.constantCoeff ℚ (a 0) = 1)
    {E E' : PS} (hE : PowerSeries.constantCoeff ℚ E = 0)
    (hE' : PowerSeries.constantCoeff ℚ E' = 0)
    (h : E * substitute a E = E' * substitute a E') : E = E' := by
  apply eq_of_all_precisions
  intro m
  apply cancel_at_precision (m+1) hE' ((constantCoeff_partial a hE m).trans ha)
  · unfold partialSubst
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow E E' i) _
  · exact eval_mul_agree h (substitute_mod a hE _) (substitute_mod a hE' _)

/-- The ordinary degree-j elementary symmetric function, evaluated at the
list of candidate logarithms. Indices and products retain multiplicities. -/
def elementary {s : ℕ} (x : Fin s → PS) (j : ℕ) : PS :=
  MvPolynomial.aeval x (MvPolynomial.esymm (Fin s) ℚ j)

private theorem elementary_top {s : ℕ} (x : Fin s → PS) :
    elementary x s = ∏ i, x i := by
  classical
  have h : Finset.powersetCard s (Finset.univ : Finset (Fin s)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin s))
  simp [elementary, MvPolynomial.esymm, h]

private theorem dvd_aeval_difference {s : ℕ} (p : MvPolynomial (Fin s) ℚ)
    {u v : Fin s → PS} {d : PS} (h : ∀ i, d ∣ u i - v i) :
    d ∣ MvPolynomial.aeval u p - MvPolynomial.aeval v p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    simpa only [map_add, add_sub_add_comm] using dvd_add hp hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.aeval_X] using dvd_mul_difference hp (h i)

/-- The actual finite symmetric polynomial for the product of truncated factors. -/
def normApprox (a : ℕ → ℚ) (s n : ℕ) : MvPolynomial (Fin s) ℚ :=
  ∏ i, ∑ j ∈ range n, MvPolynomial.C (a j) * MvPolynomial.X i ^ j

theorem normApprox_symmetric (a : ℕ → ℚ) (s n : ℕ) : (normApprox a s n).IsSymmetric := by
  intro e
  simp only [normApprox, map_prod, map_sum, map_mul, map_pow, MvPolynomial.rename_C,
    MvPolynomial.rename_X]
  exact Equiv.prod_comp e (fun i : Fin s =>
    ∑ j ∈ range n, MvPolynomial.C (a j) * MvPolynomial.X i ^ j)

/-- A universal polynomial in all the elementary functions works simultaneously
for every assignment of rational series to the wing variables. -/
theorem normApprox_representation (a : ℕ → ℚ) (s n : ℕ) :
    ∃ p : MvPolynomial (Fin s) ℚ, ∀ x : Fin s → PS,
      MvPolynomial.aeval (fun i : Fin s => elementary x (i.val + 1)) p =
        ∏ i, partialSubst (fun j => PowerSeries.C ℚ (a j)) (x i) n := by
  obtain ⟨p, hp⟩ := (MvPolynomial.esymmAlgHom_fin_bijective ℚ s).2
    ⟨normApprox a s n, normApprox_symmetric a s n⟩
  have heq : MvPolynomial.bind₁ (fun i : Fin s => MvPolynomial.esymm (Fin s) ℚ (i.val+1)) p =
      normApprox a s n := by
    exact (MvPolynomial.esymmAlgHom_apply (σ := Fin s) p).symm.trans (congrArg Subtype.val hp)
  refine ⟨p, fun x => ?_⟩
  unfold elementary
  rw [← MvPolynomial.aeval_bind₁, heq]
  simp [normApprox, partialSubst, PowerSeries.algebraMap_apply]

/-- Fix the first s-1 elementary symmetric functions of genuine wing series.
The product observation with a normalized one-variable factor recovers the last
one. Both the symmetric polynomial and its divided difference are obtained
inside the proof at every precision. -/
theorem last_elementary_unique {s : ℕ} (hs : 0 < s) (a : ℕ → ℚ) (ha : a 0 = 1)
    (x y : Fin s → PS)
    (hx : ∀ i, PowerSeries.constantCoeff ℚ (x i) = 0)
    (hy : ∀ i, PowerSeries.constantCoeff ℚ (y i) = 0)
    (hLow : ∀ j, 0 < j → j < s → elementary x j = elementary y j)
    (hObs : (∏ i, x i * substitute (fun j => PowerSeries.C ℚ (a j)) (x i)) =
            (∏ i, y i * substitute (fun j => PowerSeries.C ℚ (a j)) (y i))) :
    elementary x s = elementary y s := by
  classical
  rw [elementary_top, elementary_top]
  simp only [Finset.prod_mul_distrib] at hObs
  let c := fun j => PowerSeries.C ℚ (a j)
  have h0 : PowerSeries.constantCoeff ℚ (∏ i, y i) = 0 := by
    rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ (⟨0, hs⟩ : Fin s)) (hy ⟨0, hs⟩)]
  apply eq_of_all_precisions
  intro m
  obtain ⟨p, hp⟩ := normApprox_representation a s (m+1)
  have hd : (∏ i, x i) - (∏ i, y i) ∣
      (∏ i, partialSubst c (x i) (m+1)) - ∏ i, partialSubst c (y i) (m+1) := by
    rw [← hp x, ← hp y]
    apply dvd_aeval_difference
    intro i
    by_cases hi : i.val + 1 = s
    · simp only [hi, elementary_top, dvd_refl]
    · rw [hLow _ (by omega) (by omega)]
      simp
  have hu : PowerSeries.constantCoeff ℚ (∏ i, partialSubst c (x i) (m+1)) = 1 := by
    simp [map_prod, constantCoeff_partial c (hx _), c, ha]
  apply cancel_at_precision (m+1) h0 hu hd
  apply eval_mul_agree hObs
  · exact dvd_prod_difference _ _ _ (fun i => substitute_mod c (hx i) _)
  · exact dvd_prod_difference _ _ _ (fun i => substitute_mod c (hy i) _)

/-- Coefficients of (1 - exp(-Z))/Z, including its removable value at zero. -/
def phiCoeff (j : ℕ) : ℚ := (-1 : ℚ)^j / (Nat.factorial (j+1) : ℚ)

theorem bare_last_elementary_unique {s : ℕ} (hs : 0 < s) (x y : Fin s → PS)
    (hx : ∀ i, PowerSeries.constantCoeff ℚ (x i) = 0)
    (hy : ∀ i, PowerSeries.constantCoeff ℚ (y i) = 0)
    (hLow : ∀ j, 0 < j → j < s → elementary x j = elementary y j)
    (hObs : (∏ i, x i * substitute (fun j => PowerSeries.C ℚ (phiCoeff j)) (x i)) =
            (∏ i, y i * substitute (fun j => PowerSeries.C ℚ (phiCoeff j)) (y i))) :
    elementary x s = elementary y s :=
  last_elementary_unique hs phiCoeff (by simp [phiCoeff]) x y hx hy hLow hObs

/-- Evaluation of the formal exponential exp(-Z), with all coefficients in ℚ. -/
def negativeExp (x : PS) : PS :=
  substitute (fun j => PowerSeries.C ℚ ((-1 : ℚ)^j / (Nat.factorial j : ℚ))) x

theorem one_sub_negativeExp {x : PS} (hx : PowerSeries.constantCoeff ℚ x = 0) :
    1 - negativeExp x = x * substitute (fun j => PowerSeries.C ℚ (phiCoeff j)) x := by
  let a := fun j => PowerSeries.C ℚ ((-1 : ℚ)^j / (Nat.factorial j : ℚ))
  let c := fun j => PowerSeries.C ℚ (phiCoeff j)
  have hnext (j : ℕ) : a (j+1) = -c j := by
    simp [a, c, phiCoeff, pow_succ, neg_div]
  have hpart (n : ℕ) : partialSubst a x (n+1) = 1 - x * partialSubst c x n := by
    simp only [partialSubst, Finset.sum_range_succ', hnext]
    rw [Finset.mul_sum]
    have hsum : (∑ j ∈ range n, (-c j) * x ^ (j+1)) =
        -(∑ j ∈ range n, x * (c j * x ^ j)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    simp [a, sub_eq_add_neg, add_comm]
  apply eq_of_all_precisions
  intro m
  have hA := substitute_mod a hx (m+2)
  have hC := substitute_mod c hx (m+1)
  have hA' : (PowerSeries.X : PS)^(m+1) ∣ substitute a x - partialSubst a x (m+2) :=
    (pow_dvd_pow (PowerSeries.X : PS) (Nat.le_succ _)).trans hA
  rw [hpart (m+1)] at hA'
  have hC' := dvd_mul_of_dvd_right hC x
  change (PowerSeries.X : PS)^(m+1) ∣ (1 - substitute a x) - x * substitute c x
  convert dvd_neg.mpr (dvd_add hA' hC') using 1
  ring

/-- The monic root polynomial retains repeated root factors over the integral
domain of rational formal power series. -/
theorem multiset_eq_of_elementary {s : ℕ} (x y : Fin s → PS)
    (h : ∀ j, j ≤ s → elementary x j = elementary y j) :
    Finset.univ.val.map x = Finset.univ.val.map y := by
  classical
  let u := Finset.univ.val.map x
  let v := Finset.univ.val.map y
  have hu : u.card = s := by simp [u]
  have hv : v.card = s := by simp [v]
  have he (j : ℕ) (hj : j ≤ s) : u.esymm j = v.esymm j := by
    simpa only [elementary, MvPolynomial.aeval_esymm_eq_multiset_esymm] using h j hj
  have hpoly : (u.map (fun t => Polynomial.X - Polynomial.C t)).prod =
      (v.map (fun t => Polynomial.X - Polynomial.C t)).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hu, hv]
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hpoly

/-- Exact algebraic bare-wing conclusion with the Steiner observation in its
product-of-exponentials form. The number of wings can be one and repeated
logarithms are retained with their multiplicities. -/
theorem bare_wing_series_multiset {s : ℕ} (hs : 0 < s) (x y : Fin s → PS)
    (hx : ∀ i, PowerSeries.constantCoeff ℚ (x i) = 0)
    (hy : ∀ i, PowerSeries.constantCoeff ℚ (y i) = 0)
    (hLow : ∀ j, 0 < j → j < s → elementary x j = elementary y j)
    (hObs : (∏ i : Fin s, (1 - negativeExp (x i))) =
      (∏ i : Fin s, (1 - negativeExp (y i)))) :
    Finset.univ.val.map x = Finset.univ.val.map y := by
  have htop := bare_last_elementary_unique hs x y hx hy hLow
    (by simpa only [one_sub_negativeExp (hx _), one_sub_negativeExp (hy _)] using hObs)
  apply multiset_eq_of_elementary
  intro j hj
  obtain rfl | hjpos := Nat.eq_zero_or_pos j
  · simp [elementary]
  · rcases hj.lt_or_eq with hlt | rfl
    · exact hLow _ hjpos hlt
    · exact htop

end
end DiameterSix.Series
