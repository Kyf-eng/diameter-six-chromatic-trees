import Mathlib.Tactic

/-! First-order three-colour terms for the sole bare vertex, or for two
adjacent bare vertices. Each summand specifies one nonbare red vertex.
The prior contribution with no nonbare red vertex has been removed. -/

namespace DiameterSix.BareNeighbours
open Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

private def penalty (N : Finset I) (i : I) (y : ℚ) : ℚ := if i ∈ N then y⁻¹ else 1

/-- Sum over which nonbare vertex is red and the two possible colours
of a sole bare vertex of core excess a. -/
def oneRed (N : Finset I) (w : I → ℚ) (a : ℕ) (y g : ℚ) : ℚ :=
  ∑ i, w i * (1 + g*y^a*penalty N i y)

theorem oneRed_expansion (N : Finset I) (w : I → ℚ) (a : ℕ) (y g : ℚ) :
    oneRed N w a y g =
      (1+g*y^a)*(∑ i, w i) + (g*y^a*(y⁻¹-1))*(∑ i ∈ N, w i) := by
  classical
  have localEq (i : I) : w i * (1+g*y^a*penalty N i y) =
      (1+g*y^a)*w i + if i ∈ N then (g*y^a*(y⁻¹-1))*w i else 0 := by
    by_cases h : i ∈ N <;> simp [penalty, h] <;> ring
  simp_rw [oneRed, localEq, sum_add_distrib]
  rw [← Finset.mul_sum]
  simp [← Finset.sum_filter, ← Finset.mul_sum]

theorem neighbour_sum_of_oneRed {J : Type*} [Fintype J] [DecidableEq J]
    (N : Finset I) (P : Finset J) (w : I → ℚ) (v : J → ℚ) (a : ℕ)
    {y g : ℚ} (hy : y ≠ 0) (h₁ : y ≠ 1) (hg : g ≠ 0)
    (total : (∑ i, w i) = ∑ j, v j)
    (obs : oneRed N w a y g = oneRed P v a y g) :
    (∑ i ∈ N, w i) = ∑ j ∈ P, v j := by
  rw [oneRed_expansion, oneRed_expansion, total, add_right_inj] at obs
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hg (pow_ne_zero _ hy))
    (sub_ne_zero.mpr (fun e => h₁ (inv_eq_one.mp e)))) obs

/-- Each red vertex is summed over the four third-colour subsets of the
adjacent pair. The last term carries their shared-edge correction. -/
def pairRed (N P : Finset I) (w : I → ℚ) (a d : ℕ) (y g : ℚ) : ℚ :=
  ∑ i, w i * (1 + g*y^a*penalty N i y + g*y^d*penalty P i y -
    g*y^(a+d)*penalty N i y*penalty P i y)

theorem pairRed_expansion (N P : Finset I) (hd : Disjoint N P)
    (w : I → ℚ) (a d : ℕ) (y g : ℚ) :
    pairRed N P w a d y g = (1+g*(y^a+y^d-y^(a+d)))*(∑ i, w i) +
      g*(y⁻¹-1)*((y^a-y^(a+d))*(∑ i ∈ N, w i) + (y^d-y^(a+d))*(∑ i ∈ P, w i)) := by
  classical
  have h (i : I) :
      w i * (1+g*y^a*penalty N i y+g*y^d*penalty P i y-g*y^(a+d)*penalty N i y*penalty P i y) =
      (1+g*(y^a+y^d-y^(a+d)))*w i +
        (if i ∈ N then (g*(y⁻¹-1)*(y^a-y^(a+d)))*w i else 0) +
        (if i ∈ P then (g*(y⁻¹-1)*(y^d-y^(a+d)))*w i else 0) := by
    by_cases n : i ∈ N
    · have p : i ∉ P := Finset.disjoint_left.mp hd n
      simp [penalty, n, p]
      ring
    · by_cases p : i ∈ P <;> simp [penalty, n, p] <;> ring
  simp_rw [pairRed, h, sum_add_distrib]
  simp [← Finset.sum_filter, ← Finset.mul_sum]
  ring

/-- At x=1 the unknown terminal weights drop out. Different proposed
central excesses predict different observations at any rational y>1. -/
theorem adjacent_orientation {y : ℚ} (hy : 1 < y) {a d : ℕ} (ha : a ≠ d)
    (degrees : Multiset ℕ) (hk : ∀ k ∈ degrees, 0 < k) (hne : degrees ≠ 0) :
    let H := (degrees.map (fun k => y^k)).sum
    let b := (degrees.card : ℚ)
    (y^a - y^(a+d))*(H+a-b) + (y^d-y^(a+d))*d ≠
      (y^a-y^(a+d))*a + (y^d-y^(a+d))*(H+d-b) := by
  dsimp only
  have good (t : Multiset ℕ) (ht : ∀ k ∈ t, 0 < k) :
      (t.card : ℚ) ≤ (t.map (fun k => y^k)).sum := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons k t ih =>
      have h0 := ht k (by simp)
      have h1 := ih (fun j hj => ht j (Multiset.mem_cons_of_mem hj))
      have h2 : 1 < y^k := one_lt_pow₀ hy (Nat.ne_of_gt h0)
      simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons, Multiset.sum_cons]
      linarith
  have strict : (degrees.card : ℚ) < (degrees.map (fun k => y^k)).sum := by
    induction degrees using Multiset.induction_on with
    | empty => exact (hne rfl).elim
    | cons k t _ =>
      have hh := good t (fun j hj => hk j (Multiset.mem_cons_of_mem hj))
      have hh' := one_lt_pow₀ hy (Nat.ne_of_gt (hk k (by simp)))
      simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons, Multiset.sum_cons]
      linarith
  have hd : y^a ≠ y^d := (pow_right_injective₀ (lt_trans zero_lt_one hy) (ne_of_gt hy)).ne ha
  intro e
  apply mul_ne_zero (sub_ne_zero.mpr hd) (ne_of_gt (sub_pos.mpr strict))
  linear_combination e

end
end DiameterSix.BareNeighbours
