import DiameterSix.Series
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp

/-!
# Bare-wing cluster pools from the two observed products

The input comprises the lower elementary symmetric functions of the linear
cluster sums and the product of the rational Steiner factors. A natural number
k encodes a star with k+2 vertices, hence k+1 leaves. All pools and families
of pools are multisets.
-/

namespace DiameterSix.BareWings

open Finset DiameterSix.Series
open scoped BigOperators
noncomputable section

private abbrev deriv := PowerSeries.derivative ℚ
private abbrev cc := PowerSeries.constantCoeff ℚ
private def expCoeff (n : ℕ) : PS :=
  PowerSeries.C ℚ ((-1 : ℚ)^n / (Nat.factorial n : ℚ))

private theorem coeff_step (n : ℕ) : expCoeff (n+1) * (n+1 : ℕ) = - expCoeff n := by
  have h : ((-1 : ℚ)^(n+1) / ((n+1).factorial : ℚ)) * (n+1 : ℕ) =
      -((-1 : ℚ)^n / (n.factorial : ℚ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hn : ((n+1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
    ring
  simpa [expCoeff] using congrArg (PowerSeries.C ℚ) h

private theorem derivative_partial (x : PS) (n : ℕ) :
    deriv (partialSubst expCoeff x (n+1)) = -deriv x * partialSubst expCoeff x n := by
  induction n with
  | zero => simp [partialSubst, expCoeff]
  | succ n ih =>
    have step (r : ℕ) : partialSubst expCoeff x (r+1) =
        partialSubst expCoeff x r + expCoeff r * x ^ r := Finset.sum_range_succ _ _
    rw [step (n+1), map_add, ih, step n]
    have hz : deriv (expCoeff (n+1)) = 0 := PowerSeries.derivative_C _
    rw [Derivation.leibniz, hz, smul_zero, add_zero, Derivation.leibniz_pow,
      Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    linear_combination (x ^ n * deriv x) * coeff_step n

private theorem const_negativeExp (x : PS) : cc (negativeExp x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [negativeExp, substitute, partialSubst, PowerSeries.coeff_mk,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem derivative_negativeExp (x : PS) (hx : cc x = 0) :
    deriv (negativeExp x) = - deriv x * negativeExp x := by
  apply PowerSeries.ext
  intro m
  have h1 := PowerSeries.X_pow_dvd_iff.mp (substitute_mod expCoeff hx (m+2)) (m+1)
    (Nat.lt_succ_self _)
  have h2 := PowerSeries.X_pow_dvd_iff.mp
    (dvd_mul_of_dvd_right (substitute_mod expCoeff hx (m+1)) (- deriv x)) m (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at h1
  rw [mul_sub, map_sub, sub_eq_zero] at h2
  change PowerSeries.coeff ℚ m (deriv (substitute expCoeff x)) =
    PowerSeries.coeff ℚ m (-deriv x * substitute expCoeff x)
  rw [h2, ← derivative_partial, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, h1]

/-- The unique primitive with zero constant term, over the rationals. -/
def primitive (f : PS) : PS := PowerSeries.mk (fun n => match n with
  | 0 => 0
  | j+1 => PowerSeries.coeff ℚ j f / (j+1 : ℕ))

@[simp] theorem const_primitive (f : PS) : cc (primitive f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, primitive, PowerSeries.coeff_mk]

@[simp] theorem derivative_primitive (f : PS) : deriv (primitive f) = f := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative, primitive, PowerSeries.coeff_mk]
  simp only [Nat.cast_add, Nat.cast_one]
  exact div_mul_cancel₀ _ (by positivity)

/-- Logarithm normalized by its zero constant term, for a unit of constant term one. -/
def unitLog (P : PS) : PS := primitive (deriv P * P⁻¹)

theorem exp_log_product (P : PS) (hP : cc P = 1) : negativeExp (unitLog P) * P = 1 := by
  have hInv := PowerSeries.inv_mul_cancel P (by rw [show PowerSeries.constantCoeff ℚ P = 1 from hP]; norm_num)
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz, derivative_negativeExp (unitLog P) (const_primitive _), unitLog,
      derivative_primitive, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul]
    linear_combination (-negativeExp (primitive (deriv P * P⁻¹)) * deriv P) * hInv
  · rw [map_mul, const_negativeExp, hP, one_mul, map_one]

theorem exp_log (P : PS) (hP : cc P = 1) : negativeExp (unitLog P) = P⁻¹ := by
  calc
    _ = (negativeExp (unitLog P) * P) * P⁻¹ := by
      rw [mul_assoc, PowerSeries.mul_inv_cancel P (by change cc P ≠ 0; simp [hP]), mul_one]
    _ = _ := by rw [exp_log_product P hP, one_mul]

theorem unitLog_mul (P Q : PS) (hP : cc P = 1) (hQ : cc Q = 1) :
    unitLog (P * Q) = unitLog P + unitLog Q := by
  have hnP : PowerSeries.constantCoeff ℚ P ≠ 0 := by change cc P ≠ 0; simp [hP]
  have hnQ : PowerSeries.constantCoeff ℚ Q ≠ 0 := by change cc Q ≠ 0; simp [hQ]
  have hnPQ : PowerSeries.constantCoeff ℚ (P*Q) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hnP hnQ
  have hiP := PowerSeries.inv_mul_cancel P hnP
  have hiQ := PowerSeries.inv_mul_cancel Q hnQ
  have hiPQ := PowerSeries.inv_mul_cancel (P*Q) hnPQ
  apply PowerSeries.derivative.ext
  · rw [map_add, unitLog, unitLog, unitLog, derivative_primitive, derivative_primitive,
      derivative_primitive, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hPQne : P*Q ≠ 0 := fun h => hnPQ (by simp [h])
    apply mul_right_cancel₀ hPQne
    linear_combination (P * deriv Q + Q * deriv P) * hiPQ -
      (Q * deriv P) * hiP - (P * deriv Q) * hiQ
  · change cc (unitLog (P*Q)) = cc (unitLog P + unitLog Q)
    simp [unitLog]

theorem unitLog_injective {P Q : PS} (hP : cc P = 1) (hQ : cc Q = 1)
    (h : unitLog P = unitLog Q) : P = Q := by
  have hz : negativeExp (unitLog P) ≠ 0 := fun he => by
    have hc := const_negativeExp (unitLog P)
    simp [he] at hc
  apply mul_left_cancel₀ hz
  calc
    _ = 1 := exp_log_product P hP
    _ = _ := by rw [h, exp_log_product Q hQ]

/-- The factor contributed by a star with k+1 leaves. -/
def clusterPoly (k : ℕ) : Polynomial ℚ :=
  1 + Polynomial.C ((k : ℚ) + 1) * Polynomial.X

def poolPoly (H : Multiset ℕ) : Polynomial ℚ := (H.map clusterPoly).prod

def clusterLog (k : ℕ) : PS := unitLog (clusterPoly k : PS)

def poolLog (H : Multiset ℕ) : PS := (H.map clusterLog).sum

@[simp] theorem poolPoly_cons (k : ℕ) (H : Multiset ℕ) :
    poolPoly (k ::ₘ H) = clusterPoly k * poolPoly H := by simp [poolPoly]

private theorem cluster_constant (k : ℕ) : cc (clusterPoly k : PS) = 1 := by
  simp [cc, clusterPoly]

theorem pool_constant (H : Multiset ℕ) : cc (poolPoly H : PS) = 1 := by
  induction H using Multiset.induction_on with
  | empty => simp [poolPoly]
  | cons k H ih =>
    rw [poolPoly_cons, Polynomial.coe_mul, map_mul, cluster_constant, ih, one_mul]

theorem poolLog_eq (H : Multiset ℕ) : poolLog H = unitLog (poolPoly H : PS) := by
  induction H using Multiset.induction_on with
  | empty =>
    apply PowerSeries.derivative.ext
    · simp [poolLog, poolPoly, unitLog, deriv]
    · simp [poolLog, poolPoly, unitLog]
  | cons k H ih =>
    rw [poolPoly_cons, Polynomial.coe_mul, unitLog_mul _ _ (cluster_constant _) (pool_constant _)]
    simpa [poolLog, clusterLog] using congrArg (fun b => clusterLog k + b) ih

theorem poolLog_constant (H : Multiset ℕ) : cc (poolLog H) = 0 := by
  rw [poolLog_eq, unitLog, const_primitive]

theorem pool_negativeExp (H : Multiset ℕ) : negativeExp (poolLog H) = (poolPoly H : PS)⁻¹ := by
  rw [poolLog_eq, exp_log _ (pool_constant _)]

private def clusterRoot (k : ℕ) : ℚ := -((k : ℚ) + 1)⁻¹

private theorem cluster_roots (k : ℕ) : (clusterPoly k).roots = {clusterRoot k} := by
  let u : ℚˣ := Units.mk0 ((k : ℚ) + 1) (by positivity)
  simpa [u, clusterPoly, clusterRoot, add_comm] using
    Polynomial.roots_C_mul_X_add_C_of_IsUnit (1 : ℚ) u

theorem pool_roots (H : Multiset ℕ) : (poolPoly H).roots = H.map clusterRoot := by
  induction H using Multiset.induction_on with
  | empty => simp [poolPoly]
  | cons k H ih =>
    have hN (M : Multiset ℕ) : poolPoly M ≠ 0 := by
      intro h
      have hn := pool_constant M
      simp [h] at hn
    rw [poolPoly_cons, Polynomial.roots_mul ((poolPoly_cons k H) ▸ hN (k ::ₘ H)), cluster_roots, ih]
    simp

theorem poolPoly_injective : Function.Injective poolPoly := by
  intro P Q h
  have hr := congrArg Polynomial.roots h
  rw [pool_roots, pool_roots] at hr
  apply Multiset.map_injective (f := clusterRoot) _ hr
  intro m n he
  simpa [clusterRoot] using he

theorem poolLog_injective : Function.Injective poolLog := by
  intro P Q h
  rw [poolLog_eq, poolLog_eq] at h
  exact poolPoly_injective (Polynomial.coe_inj.mp
    (unitLog_injective (pool_constant P) (pool_constant Q) h))

/-- Recover unordered pools, including all multiplicities, when the first s-1
elementary functions of the cluster sums and the normalized Steiner product agree.
The formal exponential, its inverse, and the rational roots are all internal to
the proof. The statement also covers one wing and empty candidate pools. -/
theorem recover_bare_pools {s : ℕ} (hs : 0 < s) (F G : Fin s → Multiset ℕ)
    (hLow : ∀ (ρ : ℕ → PS) (j : ℕ), 0 < j → j < s →
      elementary (fun i => ((F i).map ρ).sum) j = elementary (fun i => ((G i).map ρ).sum) j)
    (hSteiner : (∏ i : Fin s, (1 - (poolPoly (F i) : PS)⁻¹)) =
                (∏ i : Fin s, (1 - (poolPoly (G i) : PS)⁻¹))) :
    Finset.univ.val.map F = Finset.univ.val.map G := by
  have ht := bare_wing_series_multiset hs (fun i => poolLog (F i)) (fun i => poolLog (G i))
    (fun i => poolLog_constant _) (fun i => poolLog_constant _)
    (hLow clusterLog) (by simpa only [pool_negativeExp] using hSteiner)
  apply Multiset.map_injective poolLog_injective
  simpa only [Multiset.map_map, Function.comp_def] using ht

/-- Finite multivariate star-layer observable, with one variable per cluster order. -/
def starMoment {s : ℕ} (F : Fin s → Multiset ℕ) (j : ℕ) : MvPolynomial ℕ ℚ :=
  MvPolynomial.bind₁ (fun i => ((F i).map MvPolynomial.X).sum)
    (MvPolynomial.esymm (Fin s) ℚ j)

private theorem starMoment_eval {s : ℕ} (F : Fin s → Multiset ℕ) (ρ : ℕ → PS) (j : ℕ) :
    MvPolynomial.aeval ρ (starMoment F j) = elementary (fun i => ((F i).map ρ).sum) j := by
  simp [starMoment, elementary, MvPolynomial.aeval_bind₁, map_multiset_sum, Multiset.map_map,
    Function.comp_def]

def totalWingProduct {s : ℕ} (F : Fin s → Multiset ℕ) : Polynomial ℚ :=
  ∏ i, poolPoly (F i)

def steinerWingProduct {s : ℕ} (F : Fin s → Multiset ℕ) : Polynomial ℚ :=
  ∏ i, (poolPoly (F i) - 1)

private def normalizedProduct {s : ℕ} (F : Fin s → Multiset ℕ) : PS :=
  ∏ i, (1 - (poolPoly (F i) : PS)⁻¹)

private theorem pool_nonzero (H : Multiset ℕ) : poolPoly H ≠ 0 := by
  intro he
  have h1 := pool_constant H
  simp [he] at h1

private theorem total_nonzero {s : ℕ} (F : Fin s → Multiset ℕ) : totalWingProduct F ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => pool_nonzero (F i))

private theorem clear_normalized {s : ℕ} (F : Fin s → Multiset ℕ) :
    normalizedProduct F * (totalWingProduct F : PS) = (steinerWingProduct F : PS) := by
  let emb : Polynomial ℚ →+* PS := Polynomial.coeToPowerSeries.ringHom
  change (∏ i, (1 - (poolPoly (F i) : PS)⁻¹)) * emb (∏ i, poolPoly (F i)) =
    emb (∏ i, (poolPoly (F i) - 1))
  rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change (1 - (poolPoly (F i) : PS)⁻¹) * (poolPoly (F i) : PS) = _
  rw [sub_mul, one_mul, PowerSeries.inv_mul_cancel _ (by change cc _ ≠ 0; rw [pool_constant]; norm_num)]
  simp [emb]

/-- The reconstruction statement at the actual finite polynomial interface.
After the known leafy wings have been removed, the star layer supplies moments
below s, the total pool supplies the first product and the extremal Steiner
slice supplies the second. The unknown central polynomial is eliminated in the
proof and its cluster multiset is recovered as well. -/
theorem recover_bare_and_center {s : ℕ} (hs : 0 < s) (F G : Fin s → Multiset ℕ)
    (C D : Multiset ℕ)
    (hLow : ∀ j, 0 < j → j < s → starMoment F j = starMoment G j)
    (hTotal : poolPoly C * totalWingProduct F = poolPoly D * totalWingProduct G)
    (hSteiner : poolPoly C * steinerWingProduct F = poolPoly D * steinerWingProduct G) :
    Finset.univ.val.map F = Finset.univ.val.map G ∧ C = D := by
  classical
  have hcross : steinerWingProduct F * totalWingProduct G =
      steinerWingProduct G * totalWingProduct F := by
    apply mul_left_cancel₀ (pool_nonzero C)
    linear_combination totalWingProduct G * hSteiner - steinerWingProduct G * hTotal
  have hnorm : normalizedProduct F = normalizedProduct G := by
    have hne (Y : Fin s → Multiset ℕ) : (totalWingProduct Y : PS) ≠ 0 :=
      fun h => total_nonzero Y (Polynomial.coe_eq_zero_iff.mp h)
    apply mul_right_cancel₀ (mul_ne_zero (hne F) (hne G))
    have hc := congrArg (fun p : Polynomial ℚ => (p : PS)) hcross
    simp only [Polynomial.coe_mul] at hc
    calc
      _ = (normalizedProduct F * (totalWingProduct F : PS)) * (totalWingProduct G : PS) := by ring
      _ = (normalizedProduct G * (totalWingProduct G : PS)) * (totalWingProduct F : PS) := by
        rw [clear_normalized, clear_normalized, hc]
      _ = _ := by ring
  have hfamily := recover_bare_pools hs F G (fun ρ j hj hj' => by
    simpa only [starMoment_eval] using congrArg (MvPolynomial.aeval ρ) (hLow j hj hj')) hnorm
  have hden : totalWingProduct F = totalWingProduct G := by
    simpa [totalWingProduct, Finset.prod, Multiset.map_map, Function.comp_def] using
      congrArg (fun t : Multiset (Multiset ℕ) => (t.map poolPoly).prod) hfamily
  rw [← hden] at hTotal
  exact ⟨hfamily, poolPoly_injective (mul_right_cancel₀ (total_nonzero F) hTotal)⟩

end
end DiameterSix.BareWings
