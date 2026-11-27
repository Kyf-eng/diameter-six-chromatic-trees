import Mathlib.Tactic

/-! A one-variable line restriction of the highest star layer identifies a
leaf-adjacent centre in the presence of three or more bare wings. The
arity matching comes from the already observed bare vertex types. -/

namespace DiameterSix.ManyBareWeights
open Finset Polynomial
open scoped Polynomial
noncomputable section

abbrev R := ℚ[X]

private theorem line_restriction {s : ℕ} (k m m' : Fin s → ℚ)
    (hk : ∀ i, k i ≠ 0)
    (H : ∀ r v : R,
      (∏ i, (1 + C (k i)*r + C (m i)*v)) -
      (∏ i, (1 + C (k i)*r + C (m' i)*v)) = v) (i : Fin s) :
    m i ≠ m' i ∧ ∀ j, j ≠ i → m' j / k j = m i / k i := by
  classical
  let slope := m i / k i
  let r : R := C (-(1/k i)) - C slope * X
  let fac (j : Fin s) : R := 1 + C (k j)*r + C (m' j)*X
  have ht : k i * slope = m i := by dsimp [slope]; field_simp [hk i]
  have hconst : 1 + k i * (-(1/k i)) = 0 := by field_simp [hk i]
  have linear (b : ℚ) (j : Fin s) :
      1 + C (k j)*r + C b*X = C (1 + k j*(-(1/k i))) + C (b-k j*slope)*X := by
    dsimp [r]
    simp only [map_add, map_sub, map_mul, map_one]
    ring
  have hzero : (∏ j, (1 + C (k j)*r + C (m j)*X)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [linear, hconst, ht]
    simp
  have obs := H r X
  rw [hzero, zero_sub] at obs
  change -(∏ j, fac j) = X at obs
  rw [← univ.prod_erase_mul fac (mem_univ i)] at obs
  have fi : fac i = C (m' i-m i)*X := by
    dsimp [fac]
    rw [linear, ht, hconst]
    simp
  rw [fi] at obs
  have Hunit : (∏ j ∈ univ.erase i, fac j)*C (m' i-m i) = -1 := by
    apply mul_right_cancel₀ (Polynomial.X_ne_zero (R := ℚ))
    linear_combination -obs
  constructor
  · intro e
    simp [e] at Hunit
  · intro j hj
    by_cases ne : m' j - k j * slope = 0
    · change m' j / k j = slope
      exact (div_eq_iff (hk j)).mpr (by linear_combination ne)
    exfalso
    let u : ℚ := -(1 + k j*(-(1/k i))) / (m' j-k j*slope)
    have root : Polynomial.eval u (fac j) = 0 := by
      change Polynomial.eval u (1 + C (k j)*r + C (m' j)*X) = 0
      rw [linear]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp [u]
      field_simp [ne]
      ring
    have ev := congrArg (Polynomial.eval u) Hunit
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_neg, Polynomial.eval_one] at ev
    rw [Finset.prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩) root] at ev
    norm_num at ev

/-- A difference of v between the two products in the perturbed highest
layer is impossible. The input may have repeated cluster counts. -/
theorem perturbed_products_ne {s : ℕ} (hs : 3 ≤ s) (k m m' : Fin s → ℚ)
    (hk : ∀ i, k i ≠ 0) :
    ¬ (∀ r v : R, (∏ i, (1 + C (k i)*r + C (m i)*v)) -
      (∏ i, (1 + C (k i)*r + C (m' i)*v)) = v) := by
  intro H
  let a : Fin s := ⟨0,by omega⟩
  let b : Fin s := ⟨1,by omega⟩
  let c : Fin s := ⟨2,by omega⟩
  have ab : a ≠ b := by intro e; have := congrArg Fin.val e; simp [a,b] at this
  have ac : a ≠ c := by intro e; have := congrArg Fin.val e; simp [a,c] at this
  have bc : b ≠ c := by intro e; have := congrArg Fin.val e; simp [b,c] at this
  have line := line_restriction k m m' hk H
  have ha : m a / k a = m' a / k a :=
    ((line a).2 c (Ne.symm ac)).symm |>.trans
      (((line b).2 c (Ne.symm bc)).trans ((line b).2 a ab).symm)
  exact (line a).1 ((div_left_inj' (hk a)).mp ha)

/-- A subset chooses one terminal at each listed wing. Its complementary
number of centre slots contributes consecutive factors. Orders are the
actual cluster sizes, and c is the actual centre weight. -/
def layer {s : ℕ} (c : ℕ) (F : Fin s → Multiset ℕ) (z : R) (r : ℕ → R) : R :=
  ∑ J ∈ (univ : Finset (Fin s)).powerset, (∏ i ∈ J, ((F i).map r).sum) *
    ∏ h ∈ range (s-J.card), (z + r (c+h))

private theorem changed_pool (F : Multiset ℕ) (w : ℕ) (r v : R) :
    (F.map (fun q => r + if q = w then v else 0)).sum =
    C (F.card : ℚ)*r + C (F.count w : ℚ)*v := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons q F ih =>
    by_cases h : q = w
    · simp [h, ih, Multiset.count_cons, add_mul]
      ring
    · simp [h, Ne.symm h, ih, Multiset.count_cons, add_mul]
      ring

private theorem at_last_slot {s c w : ℕ} (hs : 0 < s) (hw : c+s-1 ≤ w)
    (F : Fin s → Multiset ℕ) (r v : R) :
    layer c F (1-r) (fun q => r + if q = w then v else 0) =
    (∏ i, (1 + C ((F i).card : ℚ)*r + C ((F i).count w : ℚ)*v)) +
      if c+s-1 = w then v else 0 := by
  classical
  let L (i : Fin s) := C ((F i).card : ℚ)*r + C ((F i).count w : ℚ)*v
  have small {n : ℕ} (hh : c+n ≤ w) :
      (∏ h ∈ range n, ((1-r) + (r + if c+h = w then v else 0))) = 1 := by
    apply prod_eq_one
    intro h hmem
    have hl := mem_range.mp hmem
    rw [if_neg (by omega)]
    ring
  have slots (J : Finset (Fin s)) :
      (∏ h ∈ range (s-J.card), ((1-r) + (r + if c+h = w then v else 0))) =
      1 + if J = ∅ ∧ c+s-1 = w then v else 0 := by
    by_cases he : J = ∅
    · subst J
      simp only [card_empty, Nat.sub_zero, true_and]
      have hlast : s-1+1 = s := by omega
      rw [← hlast, Finset.prod_range_succ, small (by omega)]
      rw [show c+(s-1) = c+s-1 by omega]
      simp [hlast]
      ring
    · have hj : 0 < J.card := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      rw [small (by omega), if_neg (by simp [he]), add_zero]
  unfold layer
  simp_rw [changed_pool, slots]
  change (∑ J ∈ univ.powerset, (∏ i ∈ J, L i) *
    (1 + if J = ∅ ∧ c+s-1 = w then v else 0)) = _
  have prod_eq : (∏ i, (1 + C ((F i).card : ℚ)*r + C ((F i).count w : ℚ)*v)) =
      ∑ J ∈ univ.powerset, ∏ i ∈ J, L i := by
    rw [← Finset.prod_one_add]
    apply Finset.prod_congr rfl
    intro i _
    dsimp [L]
    ring
  rw [prod_eq]
  simp_rw [mul_add, mul_one]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases eq : c+s-1 = w
  · simp [eq, mul_ite]
  · simp [eq]

/-- The normalized highest layer for at least three bare wings uniquely
identifies the centre weight, after pairing the bare roots by arity. -/
theorem many_bare_centre_weight {s c c' : ℕ} (hs : 3 ≤ s)
    (F G : Fin s → Multiset ℕ) (hne : ∀ i, 0 < (F i).card)
    (hc : ∀ i, (F i).card = (G i).card)
    (same : ∀ z r, layer c F z r = layer c' G z r) : c = c' := by
  have no_greater {a b : ℕ} (hab : a < b) (U V : Fin s → Multiset ℕ)
      (hu : ∀ i, 0 < (U i).card) (hcard : ∀ i, (U i).card = (V i).card)
      (obs : ∀ z r, layer a U z r = layer b V z r) : False := by
    let w := b+s-1
    apply perturbed_products_ne hs
      (fun i => ((U i).card : ℚ)) (fun i => ((U i).count w : ℚ)) (fun i => ((V i).count w : ℚ))
      (fun i => by change ((U i).card : ℚ) ≠ 0; exact_mod_cast Nat.ne_of_gt (hu i))
    intro r v
    have he := obs (1-r) (fun q => r + if q = w then v else 0)
    rw [at_last_slot (by omega) (by dsimp [w]; omega),
      at_last_slot (by omega) (by dsimp [w]; omega)] at he
    simp only [show a+s-1 ≠ w by dsimp [w]; omega, if_false, add_zero,
      show b+s-1 = w by rfl, if_true, ← hcard] at he
    linear_combination he
  rcases lt_trichotomy c c' with hl | eq | hr
  · exact (no_greater hl F G hne hc same).elim
  · exact eq
  · exact (no_greater hr G F (fun i => hc i ▸ hne i) (fun i => (hc i).symm)
      (fun z r => (same z r).symm)).elim

end
end DiameterSix.ManyBareWeights
