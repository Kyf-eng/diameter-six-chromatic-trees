import DiameterSix.ManyBareWeights
import DiameterSix.StarLayer
import DiameterSix.TwoBareWeights

/-! Recovery of every bare-wing pool from the normalized highest layer
once the weight of the leaf-adjacent centre is known. -/

namespace DiameterSix.LeafyTop
open Finset Polynomial ManyBareWeights
open scoped Polynomial
noncomputable section

private def readSlot (nodes : ℕ → R) (z : R) (s : ℕ) : R[X] →ₗ[R] R :=
  ∑ j ∈ range (s+1), (Polynomial.lcoeff R j).smulRight (∏ h ∈ range j, (z + nodes h))

private theorem read_power (nodes : ℕ → R) (z : R) (s j : ℕ) (hj : j ≤ s) :
    readSlot nodes z s (X^j) = ∏ h ∈ range j, (z + nodes h) := by
  simp [readSlot, LinearMap.smulRight_apply, coeff_X_pow, Finset.sum_ite_eq',
    Nat.lt_succ_of_le hj, smul_eq_mul]

private def charPoly {s : ℕ} (F : Fin s → Multiset ℕ) (r : ℕ → R) : R[X] :=
  ∏ i, (C (((F i).map r).sum) + X)

private theorem read_char {s : ℕ} (c : ℕ) (F : Fin s → Multiset ℕ) (z : R) (r : ℕ → R) :
    readSlot (fun h => r (c+h)) z s (charPoly F r) = layer c F z r := by
  classical
  unfold charPoly layer
  rw [Finset.prod_add, map_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  have hj := Finset.mem_powerset.mp hJ
  rw [← map_prod, Finset.prod_const, ← smul_eq_C_mul, map_smul, smul_eq_mul,
    Finset.card_sdiff hj, Finset.card_univ, Fintype.card_fin, read_power]
  omega

private theorem layer_is_newton {s : ℕ} (c : ℕ) (F : Fin s → Multiset ℕ) (z : R) (r : ℕ → R) :
    layer c F z r = (StarLayer.newtonForm (fun h => r (c+h)) (charPoly F r).coeff (s+1)).eval z := by
  rw [← read_char]
  simp [readSlot, StarLayer.newtonForm, LinearMap.smulRight_apply, smul_eq_mul, mul_comm,
    Polynomial.eval_finset_sum, Polynomial.eval_prod]

private theorem char_degree {s : ℕ} (F : Fin s → Multiset ℕ) (r : ℕ → R) :
    (charPoly F r).natDegree ≤ s := by
  unfold charPoly
  apply (Polynomial.natDegree_prod_le _ _).trans
  simp

private def encode (H : Multiset ℕ) : R := (H.map (fun q => (X : R)^q)).sum

private theorem encode_injective : Function.Injective encode := by
  have coeff_encode (H : Multiset ℕ) (q : ℕ) : (encode H).coeff q = (H.count q : ℚ) := by
    induction H using Multiset.induction_on with
    | empty => simp [encode]
    | cons i H ih =>
      simp only [encode, Multiset.map_cons, Multiset.sum_cons, coeff_add, coeff_X_pow] at *
      rw [ih, Multiset.count_cons]
      by_cases h : q = i <;> simp [h, add_comm]
  intro H J h
  apply Multiset.ext.mpr
  intro q
  exact_mod_cast (coeff_encode H q).symm.trans ((congrArg (fun p : R => p.coeff q) h).trans
    (coeff_encode J q))

private theorem roots_of_pool_poly {s : ℕ} (F : Fin s → Multiset ℕ) :
    (charPoly F (fun q => (X : R)^q)).roots =
      (univ.val.map F).map (fun H => -encode H) := by
  rw [← Polynomial.roots_multiset_prod_X_sub_C ((univ.val.map F).map (fun H => -encode H))]
  congr 1
  simp [charPoly, Finset.prod, Multiset.map_map, Function.comp_def, encode, add_comm]

/-- Slot interpolation and extraction of roots recover the whole multiset
of bare wings, including repeated wings and repeated orders inside a wing. -/
theorem pools_from_layer {s c : ℕ} (F G : Fin s → Multiset ℕ)
    (same : ∀ z r, layer c F z r = layer c G z r) :
    univ.val.map F = univ.val.map G := by
  let r := fun q => (X : R)^q
  let nodes := fun h => r (c+h)
  have hN : StarLayer.newtonForm nodes (charPoly F r).coeff (s+1) =
      StarLayer.newtonForm nodes (charPoly G r).coeff (s+1) :=
    Polynomial.funext (fun z => (layer_is_newton c F z r).symm.trans
      ((same z r).trans (layer_is_newton c G z r)))
  have hp : charPoly F r = charPoly G r := by
    apply Polynomial.ext
    intro i
    by_cases hi : i ≤ s
    · exact StarLayer.newton_coefficients_unique _ _ _ _ hN i (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (char_degree F r) (by omega)),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (char_degree G r) (by omega))]
  have hroots := congrArg Polynomial.roots hp
  change (charPoly F (fun q => (X : R)^q)).roots = (charPoly G (fun q => (X : R)^q)).roots at hroots
  rw [roots_of_pool_poly, roots_of_pool_poly] at hroots
  exact Multiset.map_injective (fun _ _ h => encode_injective (neg_injective h)) hroots

private theorem layer_two (c : ℕ) (F : Fin 2 → Multiset ℕ) (z : ℚ) (r : ℕ → ℚ) :
    layer c F (C z) (fun q => C (r q)) = C (TwoBareWeights.layer c (F 0) (F 1) z r) := by
  have p (S : Multiset ℕ) : (S.map (fun q => (C (r q) : R))).sum = C (TwoBareWeights.pool S r) := by
    simp [TwoBareWeights.pool, map_multiset_sum, Multiset.map_map, Function.comp_def]
  rw [layer_is_newton]
  simp only [StarLayer.newtonForm, Finset.sum_range_succ, Finset.prod_range_succ, charPoly,
    Fin.prod_univ_two, p, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_add, coeff_C, coeff_X, Nat.reduceSub, Finset.sum_range_zero,
    Finset.prod_range_zero, Finset.sum_empty, Finset.prod_empty]
  norm_num [TwoBareWeights.layer, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, map_add, map_mul]
  ring

/-- Two or more bare wings at a leafy centre are recovered jointly
with the centre weight from the same normalized star observation. -/
theorem weight_and_pools {s c c' : ℕ} (hs : 2 ≤ s)
    (F G : Fin s → Multiset ℕ) (hne : ∀ i, 0 < (F i).card)
    (hc : ∀ i, (F i).card = (G i).card)
    (same : ∀ z r, layer c F z r = layer c' G z r) :
    c = c' ∧ univ.val.map F = univ.val.map G := by
  have hweight : c = c' := by
    rcases hs.eq_or_lt with h | h
    · subst s
      apply TwoBareWeights.two_bare_centre_weight (F 0) (F 1) (G 0) (G 1)
        (hne 0) (hc 0) (hc 1)
      intro z r
      exact Polynomial.C_injective ((layer_two c F z r).symm.trans
        ((same (C z) (fun q => C (r q))).trans (layer_two c' G z r)))
    · exact many_bare_centre_weight (by omega) F G hne hc same
  subst c'
  exact ⟨rfl, pools_from_layer F G same⟩

/-- The normalized local star factor for a centre carrying exactly k
bare roots in its component. The alternating powers encode the singleton
corrections in the actual star-coordinate change. -/
def centerBlock (c s k : ℕ) (z : R) (r : ℕ → R) : R :=
  readSlot (fun j => r (c+j)) z s ((X-C z)^k)

theorem centerBlock_binomial {c s k : ℕ} (hk : k ≤ s) (z : R) (r : ℕ → R) :
    centerBlock c s k z r =
      ∑ j ∈ range (k+1), (k.choose j : R)*(-z)^(k-j)*
        ∏ h ∈ range j, (z + r (c+h)) := by
  rw [centerBlock,sub_eq_add_neg,add_pow (X : R[X]) (-(C z : R[X])) k,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hscale : (X : R[X])^j * (-(C z))^(k-j)*(k.choose j : R[X]) =
      C ((k.choose j : R)*(-z)^(k-j))*X^j := by simp; ring
  rw [hscale,← smul_eq_C_mul,map_smul,smul_eq_mul,read_power]
  have := mem_range.mp hj
  omega

/-- The subset J contains the bare roots joined to the centre. Every
other bare root contributes either a singleton or a chosen terminal. -/
def classified {s : ℕ} (c : ℕ) (F : Fin s → Multiset ℕ) (z : R) (r : ℕ → R) : R :=
  ∑ J ∈ (univ : Finset (Fin s)).powerset, centerBlock c s J.card z r *
    ∏ i ∈ univ \ J, (z + ((F i).map r).sum)

theorem classified_eq_layer {s : ℕ} (c : ℕ) (F : Fin s → Multiset ℕ) (z : R) (r : ℕ → R) :
    classified c F z r = layer c F z r := by
  classical
  rw [← read_char, charPoly]
  have factor (i : Fin s) : C (((F i).map r).sum) + X =
      (X-C z) + C (z + ((F i).map r).sum) := by rw [map_add]; ring
  simp_rw [factor]
  rw [Finset.prod_add, map_sum, classified]
  apply sum_congr rfl
  intro J _
  rw [Finset.prod_const,← map_prod,mul_comm ((X-C z)^_),← smul_eq_C_mul,map_smul,smul_eq_mul]
  exact mul_comm _ _

theorem recovery_from_classified {s c c' : ℕ} (hs : 2 ≤ s)
    (F G : Fin s → Multiset ℕ) (hne : ∀ i, 0 < (F i).card)
    (hc : ∀ i, (F i).card = (G i).card)
    (obs : ∀ z r, classified c F z r = classified c' G z r) :
    c = c' ∧ univ.val.map F = univ.val.map G :=
  weight_and_pools hs F G hne hc (fun z r => by simpa only [classified_eq_layer] using obs z r)

end
end DiameterSix.LeafyTop
