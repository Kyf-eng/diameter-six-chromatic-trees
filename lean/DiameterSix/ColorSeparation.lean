import DiameterSix.Steiner
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Vandermonde

/-! # Separating power sums by finite alphabets

Repeated colors of weights 0,1,... produce a Vandermonde transform of their
multiplicities. A polynomial over the rationals which vanishes at every
natural multiplicity vector vanishes identically. This lets the graph
theorems start with the defining finite-variable proper-coloring polynomials. -/

noncomputable section
open Classical Finset MvPolynomial

namespace DiameterSix.Graph

private theorem zero_of_nat_grid {N : ℕ} (p : MvPolynomial (Fin N) ℚ)
    (h : ∀ v : Fin N → ℕ, eval (fun i => (v i : ℚ)) p = 0) : p = 0 := by
  classical
  let b : ℕ ↪ ℚ := ⟨Nat.cast, Nat.cast_injective⟩
  let s := fun i => (range (p.degreeOf i + 1)).map b
  apply eq_zero_of_eval_zero_at_prod_finset p s
  · intro i
    simp [s]
  · intro x hx
    choose a _ ha using fun i => mem_map.mp (hx i)
    have he : (fun i => (a i : ℚ)) = x := funext ha
    rw [← he]
    exact h a

/-- Formal polynomials in the power sums are separated by evaluating on all
finite rational alphabets. The statement allows different colors to have
the same weight. -/
theorem powerSums_separate (p : MvPolynomial ℕ ℚ)
    (h : ∀ (K : Type) [Fintype K] (x : K → ℚ), eval (fun j => ∑ a, x a ^ j) p = 0) :
    p = 0 := by
  classical
  let N := p.vars.sup id + 1
  have cover : ↑p.vars ⊆ Set.range ((↑) : Fin N → ℕ) := by
    intro i hi
    exact ⟨⟨i, Nat.lt_succ_of_le (le_sup (f := id) hi)⟩, rfl⟩
  obtain ⟨q, hq⟩ :=
    exists_rename_eq_of_vars_subset_range p ((↑) : Fin N → ℕ) Fin.val_injective cover
  let b := fun i : Fin N => (i.val : ℚ)
  let moment := fun (v : Fin N → ℚ) (j : Fin N) => ∑ i, v i * (b i)^j.val
  have hnat (v : Fin N → ℕ) : eval (moment (fun i => (v i : ℚ))) q = 0 := by
    let K := (i : Fin N) × Fin (v i)
    let x := fun a : K => b a.1
    have hz := h K x
    rw [← hq, eval_rename] at hz
    have heq : (fun j : ℕ => ∑ a : K, x a ^ j) ∘ ((↑) : Fin N → ℕ) =
        moment (fun i => (v i : ℚ)) := by
      funext j
      simp [Function.comp_def, K, x, Fintype.sum_sigma, moment, nsmul_eq_mul]
    rwa [heq] at hz
  let L := fun j : Fin N => ∑ i : Fin N,
    (X i : MvPolynomial (Fin N) ℚ) * C ((b i)^j.val)
  let Q := eval₂ C L q
  have transform (v : Fin N → ℚ) : eval v Q = eval (moment v) q := by
    change eval v (eval₂ C L q) = _
    rw [← eval_assoc]
    have hv : (eval v) ∘ L = moment v := by
      funext j
      simp [Function.comp_def, L, moment]
    rw [hv]
  have hQ : Q = 0 := zero_of_nat_grid Q (fun v => (transform _).trans (hnat v))
  have hb : Function.Injective b := fun _ _ hi => Fin.ext (Nat.cast_injective hi)
  have hunit := (Matrix.vandermonde b).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hb))
  have sur : Function.Surjective moment := Matrix.vecMul_surjective_iff_isUnit.mpr hunit
  have hq0 : q = 0 := by
    apply zero_of_nat_grid
    intro v
    obtain ⟨w, hw⟩ := sur (fun i => (v i : ℚ))
    rw [← hw, ← transform, hQ, map_zero]
  rw [← hq, hq0, map_zero]

open SimpleGraph
variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Equality of the ordinary CSFs in their defining coloring presentation.
Every finite truncation has one independent variable per color. -/
def OrdinaryCSFEq (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ n : ℕ, chromaticEval G (X : Fin n → MvPolynomial (Fin n) ℚ) =
    chromaticEval H (X : Fin n → MvPolynomial (Fin n) ℚ)

private theorem map_chromaticEval {K A B : Type*} [Fintype K] [CommRing A] [CommRing B]
    (T : SimpleGraph V) (f : A →+* B) (x : K → A) :
    f (chromaticEval T x) = chromaticEval T (fun i => f (x i)) := by
  classical
  unfold chromaticEval
  rw [map_sum]
  apply sum_congr rfl
  intro c _
  by_cases hp : ∀ u v, T.Adj u v → c u ≠ c v
  · rw [if_pos hp, if_pos hp, map_prod]
  · rw [if_neg hp, if_neg hp, map_zero]

/-- Equal proper-coloring enumerators give the same polynomial in independent
power-sum variables, including all coefficients. -/
theorem csfInPowerSums_eq_of_ordinaryCSFEq [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hG : G.IsTree) (hH : H.IsTree) (h : OrdinaryCSFEq G H) :
    csfInPowerSums G = csfInPowerSums H := by
  classical
  have rat (n : ℕ) (y : Fin n → ℚ) : chromaticEval G y = chromaticEval H y := by
    have hh := congrArg (eval y) (h n)
    simp only [map_chromaticEval, eval_X] at hh
    exact hh
  let co : ℤ →+* ℚ := Int.castRingHom ℚ
  let F := MvPolynomial.map co (csfInPowerSums G - csfInPowerSums H)
  have hF : F = 0 := by
    apply powerSums_separate
    intro K _ x
    let e := Fintype.equivFin K
    let y := fun i => x (e.symm i)
    have hv := rat (Fintype.card K) y
    rw [chromaticEval_eq_eval_csfInPowerSums hG, chromaticEval_eq_eval_csfInPowerSums hH] at hv
    have he : (fun n : ℕ => ∑ i, y i ^ n) = (fun n => ∑ i : K, x i ^ n) := by
      funext n
      exact e.symm.sum_comp (fun i => x i ^ n)
    rw [he] at hv
    change eval _ (MvPolynomial.map co _) = 0
    rw [eval_map]
    change eval₂Hom co _ (csfInPowerSums G - csfInPowerSums H) = 0
    rw [map_sub, sub_eq_zero]
    exact hv
  apply sub_eq_zero.mp
  apply (MvPolynomial.map_injective co (Int.cast_injective))
  simpa only [map_zero] using hF

/-- The two presentations of equality agree on finite unrooted trees. -/
theorem ordinaryCSFEq_iff_csfInPowerSums_eq [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hG : G.IsTree) (hH : H.IsTree) :
    OrdinaryCSFEq G H ↔ csfInPowerSums G = csfInPowerSums H := by
  refine ⟨csfInPowerSums_eq_of_ordinaryCSFEq hG hH, ?_⟩
  intro h n
  rw [chromaticEval_eq_eval_csfInPowerSums hG, chromaticEval_eq_eval_csfInPowerSums hH, h]

theorem signedPowerCoeff_eq_of_ordinaryCSFEq [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hG : G.IsTree) (hH : H.IsTree) (h : OrdinaryCSFEq G H) (p : Multiset ℕ) :
    signedPowerCoeff G p = signedPowerCoeff H p := by
  have eqn := csfInPowerSums_eq_of_ordinaryCSFEq hG hH h
  simpa only [coeff_csfInPowerSums] using congrArg (MvPolynomial.coeff (Multiset.toFinsupp p)) eqn

/-- Ordinary CSF equality, directly from proper colorings, detects diameter. -/
theorem diam_eq_of_ordinaryCSFEq [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hG : G.IsTree) (hH : H.IsTree) (h : OrdinaryCSFEq G H) : G.diam = H.diam :=
  diam_eq_of_csfInPowerSums_eq hG hH (csfInPowerSums_eq_of_ordinaryCSFEq hG hH h)

/-- Ordinary CSF equality detects every nonempty-mark Steiner histogram. -/
theorem steinerCount_eq_of_ordinaryCSFEq [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hG : G.IsTree) (hH : H.IsTree) (h : OrdinaryCSFEq G H) {j : ℕ} (hj : 0 < j) (d : ℕ) :
    steinerCount hG j d = steinerCount hH j d :=
  steinerCount_eq_of_csfInPowerSums_eq hG hH (csfInPowerSums_eq_of_ordinaryCSFEq hG hH h) hj d

end DiameterSix.Graph
