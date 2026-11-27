import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! The rational specialization and the two coefficients of the three-colour
centre observable. The identity supplied to the coefficient lemma is the
centre-colour decomposition with its unit denominator cleared. -/

namespace DiameterSix.Centre
open PowerSeries
noncomputable section

abbrev PS := PowerSeries ℚ
private abbrev cf (n : ℕ) := PowerSeries.coeff ℚ n

private lemma first_mul (a b : PS) :
    cf 1 (a*b) = cf 0 a * cf 1 b + cf 1 a * cf 0 b := by
  simp [cf, coeff_mul, Finset.Nat.sum_antidiagonal_succ]

private lemma second_mul (a b : PS) :
    cf 2 (a*b) = cf 0 a * cf 2 b + cf 1 a * cf 1 b + cf 2 a * cf 0 b := by
  simp [cf, coeff_mul, Finset.Nat.sum_antidiagonal_succ, add_assoc]

private lemma zero_mul_coeff (a b : PS) :
    cf 0 (a*b) = cf 0 a * cf 0 b := by simp [cf, coeff_zero_eq_constantCoeff_apply]

/-- The two coefficients, without any assumption on the unknown second
coefficient of the blue-centre product. -/
theorem two_coefficients {J B G K P : PS} {M : ℚ}
    (obs : P * (J - B*G) = X * (C ℚ M * K))
    (b0 : cf 0 B = 0) (g0 : cf 0 G = 1) (p0 : cf 0 P = 1) :
    cf 1 J = cf 1 B + M * cf 0 K ∧
    cf 2 J = cf 2 B + cf 1 B * cf 1 G + M * (cf 1 K - cf 0 K * cf 1 P) := by
  have hj0 := congrArg (cf 0) obs
  simp only [zero_mul_coeff, map_sub, b0, g0, p0, zero_mul, sub_zero, one_mul] at hj0
  have j0 : cf 0 J = 0 := by simpa [cf, coeff_zero_eq_constantCoeff_apply] using hj0
  have h1 := congrArg (cf 1) obs
  have h2 := congrArg (cf 2) obs
  change cf 1 (P * (J - B*G)) = coeff ℚ (0+1) (X * (C ℚ M * K)) at h1
  change cf 2 (P * (J - B*G)) = coeff ℚ (1+1) (X * (C ℚ M * K)) at h2
  simp only [coeff_succ_X_mul, coeff_C_mul, first_mul, zero_mul_coeff, map_sub,
    j0, b0, g0, p0, zero_mul, sub_zero, one_mul, mul_one, mul_zero, zero_add, add_zero] at h1
  simp only [coeff_succ_X_mul, coeff_C_mul, second_mul, first_mul, zero_mul_coeff, map_sub,
    j0, b0, g0, p0, zero_mul, sub_zero, one_mul, mul_one, mul_zero, zero_add, add_zero] at h2
  change cf 1 J - cf 1 B = M * cf 0 K at h1
  constructor
  · linarith
  · linear_combination h2 - cf 1 P * h1

/-- The positive rational point used to kill a maximum bare-wing factor. -/
def rootX (y : ℚ) (d : ℕ) : ℚ := (y^(d+1)-1)/(y^d-1)

theorem rootX_gt {y : ℚ} {d : ℕ} (hy : 1 < y) (hd : 0 < d) :
    y < rootX y d := by
  have hn : 1 < y^d := one_lt_pow₀ hy hd.ne'
  rw [rootX, lt_div_iff₀ (sub_pos.mpr hn), pow_succ]
  linarith

theorem gamma_at_root {y : ℚ} {d : ℕ} (hy : 1 < y) (hd : 0 < d) :
    (rootX y d - y)/(1-rootX y d) = -(y^d)⁻¹ := by
  have hn : y^d - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hy hd.ne'))
  have hx : 1-rootX y d ≠ 0 := sub_ne_zero.mpr (ne_of_lt (hy.trans (rootX_gt hy hd)))
  have hp : y^d ≠ 0 := pow_ne_zero _ (by linarith)
  field_simp [hx, hp]
  unfold rootX
  field_simp [hn]
  ring

/-- At the chosen point all of the red-centre factors have positive constant term. -/
theorem red_factor_positive {y : ℚ} {d k : ℕ} (hy : 1 < y) (hk : 0 < k) (hkd : k ≤ d) :
    0 < 1 - y^(k-1) / y^d := by
  have hp : 0 < y^d := pow_pos (by linarith) _
  apply sub_pos.mpr
  rw [div_lt_one hp]
  exact pow_lt_pow_right₀ hy (by omega)

/-- A nonzero valuation for y and zero valuation for x force unique exponents. -/
theorem centre_type_of_mass {x y : ℚ} (hx : 1 < x) (hy : 0 < y)
    (vx : padicValRat 2 x = 0) (vy : padicValRat 2 y ≠ 0)
    {c d c' d' : ℕ} (h : x^c * y^d = x^c' * y^d') : c = c' ∧ d = d' := by
  have hxn : x ≠ 0 := by linarith
  have hyn : y ≠ 0 := hy.ne'
  have hv := congrArg (padicValRat 2) h
  simp only [padicValRat.mul (pow_ne_zero _ hxn) (pow_ne_zero _ hyn),
    padicValRat.pow hxn, padicValRat.pow hyn, vx, mul_zero, zero_add] at hv
  have hdd : d = d' := by exact_mod_cast (mul_right_cancel₀ vy hv)
  subst d'
  exact ⟨(pow_right_inj₀ (by linarith : 0 < x) hx.ne').mp
    (mul_right_cancel₀ (pow_ne_zero _ hyn) h), rfl⟩

/-- For positive valuation of y, both numerator and denominator of rootX
have valuation zero. This also covers composite even specializations. -/
theorem rootX_val {y : ℚ} {d : ℕ} (hy : 1 < y) (hd : 0 < d)
    (vy : 0 < padicValRat 2 y) : padicValRat 2 (rootX y d) = 0 := by
  have unit (j : ℕ) (hj : 0 < j) : padicValRat 2 (y^j-1) = 0 := by
    have hpow : 1 < y^j := one_lt_pow₀ hy hj.ne'
    have vpow : 0 < padicValRat 2 (y^j) := by
      rw [padicValRat.pow (by linarith : y ≠ 0)]
      positivity
    rw [show y^j-1 = -1 + y^j by ring]
    rw [padicValRat.add_eq_of_lt (by linarith) (by norm_num) (by positivity)
      (by simpa using vpow)]
    simp
  rw [rootX, padicValRat.div (sub_ne_zero.mpr (one_lt_pow₀ hy (by omega : d+1 ≠ 0)).ne')
    (sub_ne_zero.mpr (one_lt_pow₀ hy hd.ne').ne'), unit _ (by omega), unit _ hd, sub_zero]

theorem even_specialization_type {y d : ℕ} (hy : 1 < y) (hd : 0 < d) (he : 2 ∣ y)
    {c a c' a' : ℕ} (hm : (rootX y d)^c * (y:ℚ)^a = (rootX y d)^c' * (y:ℚ)^a') :
    c = c' ∧ a = a' := by
  have hQ : (1:ℚ) < y := by exact_mod_cast hy
  have hv : 0 < padicValRat 2 (y:ℚ) := by
    rw [padicValRat.of_nat]
    exact_mod_cast (one_le_padicValNat_of_dvd (by omega : 0 < y) he)
  exact centre_type_of_mass (hQ.trans (rootX_gt hQ hd)) (by linarith)
    (rootX_val hQ hd hv) hv.ne' hm

/-- Evaluate the first n multiplicity digits at the rational base x. -/
def poolValue (x : ℚ) (f : ℕ → ℕ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (f i : ℚ) * x^i

private lemma poolValue_lt {x : ℚ} (hx : 1 < x) (f : ℕ → ℕ)
    (hf : ∀ i, (f i : ℚ) + 1 ≤ x) (n : ℕ) : poolValue x f n < x^n := by
  induction n with
  | zero => simp [poolValue]
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right (hf n) (show 0 ≤ x^n by positivity)
    rw [poolValue, Finset.sum_range_succ, pow_succ]
    change poolValue x f n + (f n : ℚ)*x^n < x^n*x
    linarith

/-- Bounded nonnegative multiplicities can be decoded at any sufficiently
large rational base, with no integrality requirement on the base. -/
theorem poolValue_injective {x : ℚ} (hx : 1 < x) (f g : ℕ → ℕ)
    (hf : ∀ i, (f i : ℚ) + 1 ≤ x) (hg : ∀ i, (g i : ℚ) + 1 ≤ x) (n : ℕ)
    (h : poolValue x f n = poolValue x g n) : ∀ i < n, f i = g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [poolValue, Finset.sum_range_succ] at h
    change poolValue x f n + (f n : ℚ) * x^n = poolValue x g n + (g n : ℚ)*x^n at h
    have hp : 0 ≤ x^n := by positivity
    have nonneg (u : ℕ → ℕ) : 0 ≤ poolValue x u n := by
      apply Finset.sum_nonneg
      intro i _
      positivity
    have bound (u v : ℕ → ℕ) (hu : ∀ i, (u i : ℚ)+1 ≤ x) (hsmall : u n < v n) :
        poolValue x u n + (u n : ℚ)*x^n < poolValue x v n + (v n : ℚ)*x^n := by
      have hq : (u n:ℚ)+1 ≤ (v n:ℚ) := by exact_mod_cast hsmall
      have hm := mul_le_mul_of_nonneg_right hq hp
      linarith [nonneg v, poolValue_lt hx u hu n]
    have digit : f n = g n := by
      rcases lt_trichotomy (f n) (g n) with hlt | heq | hgt
      · exact False.elim ((bound f g hf hlt).ne h)
      · exact heq
      · exact False.elim ((bound g f hg hgt).ne h.symm)
    rw [digit] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih (add_right_cancel h) i hlt
    · exact digit

/-- The actual central terminal factor, with a separate factor for each copy. -/
def terminalProduct (x : ℚ) (s : Multiset ℕ) : PS :=
  (s.map fun q => (1 : PS) + X * C ℚ (x^q)).prod

theorem terminalProduct_zero (x : ℚ) (s : Multiset ℕ) :
    cf 0 (terminalProduct x s) = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [terminalProduct, cf, coeff_zero_eq_constantCoeff_apply]
  | cons q s ih =>
    simp only [terminalProduct, Multiset.map_cons, Multiset.prod_cons] at *
    rw [zero_mul_coeff, ih]
    simp [cf, coeff_zero_eq_constantCoeff_apply]

theorem terminalProduct_one (x : ℚ) (s : Multiset ℕ) :
    cf 1 (terminalProduct x s) = (s.map (fun q => x^q)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [terminalProduct, cf, coeff_one]
  | cons q s ih =>
    simp only [terminalProduct, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    change cf 1 ((1 + X * C ℚ (x^q))*terminalProduct x s) = _
    rw [first_mul, ih, terminalProduct_zero]
    simp [cf, coeff_zero_eq_constantCoeff_apply, coeff_mul_C, coeff_one, add_comm]

private lemma terminalProduct_counts (x : ℚ) (s : Multiset ℕ) (n : ℕ)
    (hs : ∀ a ∈ s, a < n) :
    cf 1 (terminalProduct x s) = poolValue x (fun i => s.count i) n := by
  rw [terminalProduct_one, Finset.sum_multiset_map_count, poolValue]
  simp only [nsmul_eq_mul]
  apply Finset.sum_subset_zero_on_sdiff
  · intro i hi
    exact Finset.mem_range.mpr (hs i (Multiset.mem_toFinset.mp hi))
  · intro i hi
    have hi' := (Finset.mem_sdiff.mp hi).2
    simp only [Multiset.mem_toFinset] at hi'
    simp [Multiset.count_eq_zero.mpr hi']
  · simp

/-- Final two-coefficient comparison on a common blue product B and common
red correction K. The hypotheses on G's first coefficient express the
shared residual terminal pool and wing types once the centre type is known. -/
theorem recover_centre {n y d : ℕ} (hy : 1 < y) (hd : 0 < d) (he : 2 ∣ y)
    (hny : n+1 ≤ y) (s r : Multiset ℕ) (hs : s.card ≤ n) (hr : r.card ≤ n)
    (hsq : ∀ i ∈ s, i ≤ n) (hrq : ∀ i ∈ r, i ≤ n)
    {c a c' a' : ℕ} {J B G G' K : PS}
    (b0 : cf 0 B = 0) (k0 : cf 0 K ≠ 0)
    (g0 : cf 0 G = 1) (g0' : cf 0 G' = 1)
    (g1 : c = c' → a = a' → cf 1 G = cf 1 G')
    (obs : terminalProduct (rootX y d) s * (J-B*G) =
      X * (C ℚ ((rootX y d)^c*(y:ℚ)^a) * K))
    (obs' : terminalProduct (rootX y d) r * (J-B*G') =
      X * (C ℚ ((rootX y d)^c'*(y:ℚ)^a') * K)) :
    c = c' ∧ a = a' ∧ s = r := by
  have hrx := rootX_gt (y := (y:ℚ)) (by exact_mod_cast hy) hd
  have hx : 1 < rootX y d := lt_trans (by exact_mod_cast hy) hrx
  obtain ⟨hJ,hJ'⟩ := two_coefficients obs b0 g0 (terminalProduct_zero _ _)
  obtain ⟨hR,hR'⟩ := two_coefficients obs' b0 g0' (terminalProduct_zero _ _)
  have mass := mul_right_cancel₀ k0 (add_left_cancel (hJ.symm.trans hR))
  obtain ⟨hc,ha⟩ := even_specialization_type hy hd he mass
  have hG := g1 hc ha
  subst c'
  subst a'
  rw [← hG] at hR'
  have hnz : (rootX y d)^c * (y:ℚ)^a ≠ 0 := by positivity
  have hP := mul_left_cancel₀ hnz (add_left_cancel (hJ'.symm.trans hR'))
  have hcoeff := mul_left_cancel₀ k0 (sub_right_inj.mp hP)
  rw [terminalProduct_counts _ s (n+1) (by intro i hi; exact Nat.lt_succ_of_le (hsq i hi)),
      terminalProduct_counts _ r (n+1) (by intro i hi; exact Nat.lt_succ_of_le (hrq i hi))] at hcoeff
  have digits (t : Multiset ℕ) (ht : t.card ≤ n) (i : ℕ) :
      (t.count i : ℚ) + 1 ≤ rootX y d := by
    have h : t.count i + 1 ≤ y := (Nat.succ_le_succ ((Multiset.count_le_card _ _).trans ht)).trans hny
    exact (by exact_mod_cast h : (t.count i:ℚ)+1 ≤ y).trans hrx.le
  have hdigits := poolValue_injective hx _ _ (digits s hs) (digits r hr) _ hcoeff
  refine ⟨rfl,rfl, Multiset.ext.mpr ?_⟩
  intro i
  by_cases hi : i < n+1
  · exact hdigits i hi
  · have hsn : i ∉ s := fun h => hi (Nat.lt_succ_of_le (hsq i h))
    have hrn : i ∉ r := fun h => hi (Nat.lt_succ_of_le (hrq i h))
    simp [Multiset.count_eq_zero.mpr hsn, Multiset.count_eq_zero.mpr hrn]

abbrev Wing := ℕ × Multiset ℕ

def pools (w : Multiset Wing) : Multiset ℕ := (w.map Prod.snd).sum
def rootTypes (w : Multiset Wing) : Multiset (ℕ × ℕ) := w.map (fun i => (i.1,i.2.card))

def leafyProduct (x y : ℚ) (w : Multiset Wing) : PS :=
  (w.map fun i => terminalProduct x i.2 + X * C ℚ (x^i.1 * y^i.2.card)).prod

private theorem leafy_zero (x y : ℚ) (w : Multiset Wing) :
    cf 0 (leafyProduct x y w) = 1 := by
  induction w using Multiset.induction_on with
  | empty => simp [leafyProduct, cf, coeff_zero_eq_constantCoeff_apply]
  | cons i w ih =>
    simp only [leafyProduct, Multiset.map_cons, Multiset.prod_cons] at *
    rw [zero_mul_coeff, ih, mul_one, map_add, terminalProduct_zero]
    simp [cf, coeff_zero_eq_constantCoeff_apply]

private theorem leafy_one (x y : ℚ) (w : Multiset Wing) :
    cf 1 (leafyProduct x y w) = ((pools w).map (fun q => x^q)).sum +
      ((rootTypes w).map (fun i => x^i.1 * y^i.2)).sum := by
  induction w using Multiset.induction_on with
  | empty => simp [leafyProduct, pools, rootTypes, cf, coeff_one]
  | cons i w ih =>
    simp only [leafyProduct, Multiset.map_cons, Multiset.prod_cons]
    change cf 1 ((terminalProduct x i.2 + X * C ℚ (x^i.1*y^i.2.card)) * leafyProduct x y w) = _
    rw [first_mul, map_add, map_add, terminalProduct_zero, terminalProduct_one,
      leafy_zero, ih]
    simp [pools, rootTypes, cf, coeff_mul_C, Multiset.map_add, add_comm, add_left_comm, add_assoc]

def shiftedTerminal (x y : ℚ) (s : Multiset ℕ) : PS :=
  (s.map fun q => (1 : PS) + X * C ℚ (x^q/y)).prod

private theorem shifted_zero (x y : ℚ) (s : Multiset ℕ) :
    cf 0 (shiftedTerminal x y s) = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [shiftedTerminal, cf, coeff_zero_eq_constantCoeff_apply]
  | cons q s ih =>
    simp only [shiftedTerminal, Multiset.map_cons, Multiset.prod_cons] at *
    rw [zero_mul_coeff, ih]
    simp [cf, coeff_zero_eq_constantCoeff_apply]

def thirdActivity (x y : ℚ) : PS :=
  C ℚ ((x-y)/(1-x)) + X*C ℚ (x^2/(1-x))

def blueFactor (x y : ℚ) (s : Multiset ℕ) : PS :=
  terminalProduct x s + X*C ℚ (x*y^s.card) +
    C ℚ (y^s.card) * thirdActivity x y * shiftedTerminal x y s

def redFactor (x y : ℚ) (s : Multiset ℕ) : PS :=
  terminalProduct x s + C ℚ (y^(s.card-1)) * thirdActivity x y * shiftedTerminal x y s

private theorem gamma_zero (x y : ℚ) : cf 0 (thirdActivity x y) = (x-y)/(1-x) := by
  simp [thirdActivity, cf, coeff_zero_eq_constantCoeff_apply]

theorem blue_at_max {y : ℚ} (hy : 1 < y) {d : ℕ} (hd : 0 < d)
    (s : Multiset ℕ) (hs : s.card = d) : cf 0 (blueFactor (rootX y d) y s) = 0 := by
  simp only [blueFactor, map_add, zero_mul_coeff, terminalProduct_zero, shifted_zero,
    gamma_zero, gamma_at_root hy hd, hs]
  have hn : y^d ≠ 0 := pow_ne_zero _ (by linarith)
  simp [cf, coeff_zero_eq_constantCoeff_apply, hn]

theorem red_at_all {y : ℚ} (hy : 1 < y) {d : ℕ} (s : Multiset ℕ)
    (hs : 0 < s.card) (hle : s.card ≤ d) : 0 < cf 0 (redFactor (rootX y d) y s) := by
  simp only [redFactor, map_add, zero_mul_coeff, terminalProduct_zero, shifted_zero,
    gamma_zero, gamma_at_root hy (lt_of_lt_of_le hs hle)]
  simpa [cf, coeff_zero_eq_constantCoeff_apply, div_eq_mul_inv, sub_eq_add_neg]
    using red_factor_positive hy hs hle

def centreObservable (x y : ℚ) (bare : Multiset (Multiset ℕ)) (s : Multiset ℕ)
    (w : Multiset Wing) (c a : ℕ) : PS :=
  (bare.map (blueFactor x y)).prod * (terminalProduct x s * leafyProduct x y w) +
  X * (C ℚ (x^c*y^a) * (terminalProduct x (s+pools w) * (bare.map (redFactor x y)).prod))
      * (terminalProduct x s)⁻¹

private theorem clear_centre (x y : ℚ) (bare : Multiset (Multiset ℕ)) (s : Multiset ℕ)
    (w : Multiset Wing) (c a : ℕ) :
    terminalProduct x s * (centreObservable x y bare s w c a -
      (bare.map (blueFactor x y)).prod * (terminalProduct x s * leafyProduct x y w)) =
    X * (C ℚ (x^c*y^a) * (terminalProduct x (s+pools w) * (bare.map (redFactor x y)).prod)) := by
  simp only [centreObservable, add_sub_cancel_left]
  rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by
    simpa [cf, coeff_zero_eq_constantCoeff_apply] using (terminalProduct_zero x s).trans_ne one_ne_zero),
    mul_one]

/-- Full local comparison in actual wing parameters. Its observations are the
three-colour centre decomposition, the common bare pools, the unallocated
terminal pool and the joint interior type bag. -/
theorem recover_from_wing_products {n y d : ℕ} (hy : 1 < y) (hd : 0 < d)
    (he : 2 ∣ y) (hny : n+1 ≤ y) (bare : Multiset (Multiset ℕ))
    (hmax : ∃ s ∈ bare, s.card = d) (hbare : ∀ s ∈ bare, 0 < s.card ∧ s.card ≤ d)
    (s r : Multiset ℕ) (w v : Multiset Wing) {c a c' a' : ℕ}
    (hs : s.card ≤ n) (hr : r.card ≤ n)
    (hsq : ∀ i ∈ s, i ≤ n) (hrq : ∀ i ∈ r, i ≤ n)
    (total : s + pools w = r + pools v)
    (types : (c,a) ::ₘ rootTypes w = (c',a') ::ₘ rootTypes v)
    (obs : centreObservable (rootX y d) y bare s w c a =
      centreObservable (rootX y d) y bare r v c' a') :
    c = c' ∧ a = a' ∧ s = r := by
  classical
  let x := rootX y d
  have hQ : (1:ℚ) < y := by exact_mod_cast hy
  have map0 (f : Multiset ℕ → PS) :
      cf 0 ((bare.map f).prod) = (bare.map fun s => cf 0 (f s)).prod := by
    simp [cf, coeff_zero_eq_constantCoeff_apply, map_multiset_prod, Multiset.map_map, Function.comp_def]
  have b0 : cf 0 ((bare.map (blueFactor x y)).prod) = 0 := by
    rw [map0, Multiset.prod_eq_zero_iff]
    obtain ⟨t,ht,hc⟩ := hmax
    exact Multiset.mem_map.mpr ⟨t,ht,blue_at_max hQ hd t hc⟩
  have kr : 0 < cf 0 ((bare.map (redFactor x y)).prod) := by
    rw [map0]
    apply Multiset.prod_pos
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hz
    exact red_at_all hQ t (hbare t ht).1 (hbare t ht).2
  have k0 : cf 0 (terminalProduct x (s+pools w) * (bare.map (redFactor x y)).prod) ≠ 0 := by
    rw [zero_mul_coeff, terminalProduct_zero, one_mul]
    exact kr.ne'
  have g0 (t : Multiset ℕ) (l : Multiset Wing) :
      cf 0 (terminalProduct x t * leafyProduct x y l) = 1 := by
    rw [zero_mul_coeff, terminalProduct_zero, leafy_zero, one_mul]
  have g1 (t : Multiset ℕ) (l : Multiset Wing) :
      cf 1 (terminalProduct x t * leafyProduct x y l) =
        ((t+pools l).map (fun q => x^q)).sum +
          ((rootTypes l).map fun i => x^i.1*(y:ℚ)^i.2).sum := by
    rw [first_mul, terminalProduct_zero, leafy_one, terminalProduct_one, leafy_zero]
    simp [add_comm, add_left_comm, add_assoc]
  have h1 (hc : c = c') (ha : a = a') :
      cf 1 (terminalProduct x s * leafyProduct x y w) =
        cf 1 (terminalProduct x r * leafyProduct x y v) := by
    subst c'
    subst a'
    have labels : rootTypes w = rootTypes v := by simpa using types
    rw [g1, g1, total, labels]
  have right := clear_centre x y bare r v c' a'
  change centreObservable x y bare s w c a = centreObservable x y bare r v c' a' at obs
  rw [← total, ← obs] at right
  exact recover_centre hy hd he hny s r hs hr hsq hrq b0 k0 (g0 _ _) (g0 _ _) h1
    (clear_centre x y bare s w c a) right

end
end DiameterSix.Centre
