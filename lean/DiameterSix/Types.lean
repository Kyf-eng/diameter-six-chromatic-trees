import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Multiset.UnionInter
import Mathlib.Tactic

/-! Inversion at t=0 of the two-colour observable. The argument uses positive
exponents throughout; a natural-number entry e represents exponent e+1. -/

namespace DiameterSix.Types
open Polynomial
noncomputable section

def binomialProduct (s : Multiset ℕ) : Polynomial ℚ :=
  (s.map fun e => (1 : Polynomial ℚ) - X^(e+1)).prod

private theorem product_cons (m : ℕ) (s : Multiset ℕ) :
    binomialProduct (m ::ₘ s) = binomialProduct s - binomialProduct s * X^(m+1) := by
  simp [binomialProduct, sub_mul, mul_comm]

private theorem product_add (s t : Multiset ℕ) :
    binomialProduct (s+t) = binomialProduct s * binomialProduct t := by
  simp [binomialProduct]

theorem product_constant (s : Multiset ℕ) : (binomialProduct s).coeff 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [binomialProduct]
  | cons m s ih => simp [product_cons, coeff_mul_X_pow', ih]

theorem lowest_coefficient (s : Multiset ℕ) (k : ℕ) (hk : ∀ m ∈ s, k ≤ m) :
    (binomialProduct s).coeff (k+1) = -(s.count k : ℚ) := by
  induction s using Multiset.induction_on with
  | empty => simp [binomialProduct, coeff_one]
  | cons m s ih =>
    have hkm := hk m (by simp)
    have hrest : ∀ a ∈ s, k ≤ a := fun a ha => hk a (Multiset.mem_cons_of_mem ha)
    rw [product_cons, coeff_sub, coeff_mul_X_pow', ih hrest]
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · simp [product_constant, Multiset.count_cons, add_comm]
      ring
    · simp [show ¬m+1 ≤ k+1 by omega, Multiset.count_cons, ne_of_lt hlt, ne_of_gt hlt]

/-- Equal products of 1-X^e, e positive, have the same factors with multiplicity.
Cancel common copies before using the first differing coefficient. -/
theorem binomialProduct_injective : Function.Injective binomialProduct := by
  classical
  intro s t h
  by_contra hst
  have diff : ∃ k, s.count k ≠ t.count k := by
    by_contra! he
    exact hst (Multiset.ext.mpr he)
  let k := Nat.find diff
  have hk : s.count k ≠ t.count k := Nat.find_spec diff
  have small (j : ℕ) (hj : j < k) : s.count j = t.count j := by
    by_contra hn
    exact (Nat.not_le_of_lt hj) (Nat.find_min' diff hn)
  have cancel : binomialProduct (s-t) * binomialProduct (s ∩ t) =
      binomialProduct (t-s) * binomialProduct (s ∩ t) := by
    rw [← product_add, Multiset.sub_add_inter, ← product_add,
      Multiset.inter_comm s t, Multiset.sub_add_inter]
    exact h
  have unit : binomialProduct (s ∩ t) ≠ 0 := by
    intro hz
    have := product_constant (s ∩ t)
    simp [hz] at this
  have he := congrArg (fun p : Polynomial ℚ => p.coeff (k+1)) (mul_right_cancel₀ unit cancel)
  have left : ∀ j ∈ s-t, k ≤ j := by
    intro j hj
    by_contra! hlt
    have hc := Multiset.count_pos.mpr hj
    rw [Multiset.count_sub, small j hlt, Nat.sub_self] at hc
    omega
  have right : ∀ j ∈ t-s, k ≤ j := by
    intro j hj
    by_contra! hlt
    have hc := Multiset.count_pos.mpr hj
    rw [Multiset.count_sub, small j hlt, Nat.sub_self] at hc
    omega
  change (binomialProduct (s-t)).coeff (k+1) = (binomialProduct (t-s)).coeff (k+1) at he
  rw [lowest_coefficient _ _ left, lowest_coefficient _ _ right, neg_inj,
      Multiset.count_sub, Multiset.count_sub, Nat.cast_inj] at he
  omega

/-- The first coordinate fits in a single radix digit, and the positive
exponent excludes a bare terminal. -/
abbrev CoreType (n : ℕ) := {p : Fin (n+1) × ℕ // 0 < p.1.val + (n+1)*p.2}

def typeIndex {n : ℕ} (p : CoreType n) : ℕ := p.val.1.val + (n+1)*p.val.2 - 1

theorem typeIndex_injective (n : ℕ) : Function.Injective (typeIndex (n := n)) := by
  intro p q h
  have hp := p.property
  have hq := q.property
  simp only [typeIndex] at h
  have hh : p.val.1.val + (n+1)*p.val.2 = q.val.1.val + (n+1)*q.val.2 := by omega
  have rem := congrArg (fun v => v % (n+1)) hh
  simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt, p.val.1.isLt, q.val.1.isLt,
        Nat.mul_comm] at rem
  rw [rem] at hh
  have quo := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n+1) (Nat.add_left_cancel hh)
  exact Subtype.ext (Prod.ext (Fin.ext rem) quo)

/-- The univariate specialization of the t=0 product determines the joint
core excess-degree and leaf-adjacency multiset. -/
theorem recover_core_types (n : ℕ) (s t : Multiset (CoreType n))
    (h : binomialProduct (s.map typeIndex) = binomialProduct (t.map typeIndex)) : s = t :=
  Multiset.map_injective (typeIndex_injective n) (binomialProduct_injective h)

end
end DiameterSix.Types
