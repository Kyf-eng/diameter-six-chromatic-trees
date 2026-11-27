import DiameterSix.CoreStarCuts
import DiameterSix.StarBlocks

/-! Star coordinates over the coefficient ring ℚ[ρ₀,ρ₁,…][u].
The outer polynomial variable records the number of nonsingleton star factors.
Index m denotes the cluster order m+2. -/

namespace DiameterSix
open Classical Finset Polynomial CoreStarCuts StarBlocks
open scoped Polynomial BigOperators
noncomputable section

abbrev StarRing := StarBlocks.Star
abbrev TauRing := Polynomial StarRing
abbrev singletonStar : StarRing := X
abbrev rho (m : ℕ) : StarRing := C (MvPolynomial.X m)

/-- The prescribed substitution on the genuine independent star variables. -/
def gradedSlot (q : ℕ) : TauRing :=
  if 2 ≤ q then C (slot (q-2)) * X else C singletonStar

@[simp] theorem gradedSlot_one : gradedSlot 1 = C singletonStar := rfl
@[simp] theorem gradedSlot_add_two (m : ℕ) : gradedSlot (m+2) = C (slot m) * X := by
  simp [gradedSlot]

theorem slot_succ (m : ℕ) : slot (m+1) = slot m * (singletonStar + rho m) :=
  prod_range_succ _ _

theorem slot_nonzero (m : ℕ) : slot m ≠ 0 := by
  induction m with
  | zero => simp [slot]
  | succ m ih =>
    rw [slot_succ]
    exact mul_ne_zero ih (Polynomial.X_add_C_ne_zero _)

/-- An arbitrary core block contributes at most one power of τ. -/
theorem starBlock_degree (k l : ℕ) : (starBlock gradedSlot k l).natDegree ≤ 1 := by
  unfold starBlock
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hc : ((k-1).choose j : TauRing) * (-gradedSlot 1)^j =
      C (((k-1).choose j : StarRing) * (-singletonStar)^j) := by simp
  rw [hc]
  apply (natDegree_C_mul_le _ _).trans
  by_cases h : 2 ≤ k+l-j
  · simp only [gradedSlot, if_pos h]
    exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
  · simp [gradedSlot, h]

@[simp] theorem starBlock_isolated :
    starBlock gradedSlot 1 0 = C singletonStar := by simp [starBlock]

@[simp] theorem starBlock_terminal (m : ℕ) :
    starBlock gradedSlot 1 (m+1) = C (slot m) * X := by
  simp [starBlock, show 1 + (m+1) = m+2 by omega]

theorem starBlock_with_root (m : ℕ) :
    starBlock gradedSlot 2 (m+1) = C (slot m * rho m) * X := by
  simp [starBlock, sum_range_succ, show 2 + (m+1) = m+1+2 by omega, slot_succ]
  ring

/-- The coefficient contributed by the central component with k retained
wing roots, including k=0. The constant term of that block is discarded. -/
theorem starBlock_central {s k : ℕ} (hk : k ≤ s) :
    (starBlock gradedSlot (k+1) 0).coeff 1 = bareBlock s k := by
  simp only [starBlock, finset_sum_coeff, gradedSlot_one, Nat.add_sub_cancel,
    Nat.add_zero]
  have term (j : ℕ) :
      ((((k.choose j : TauRing) * (-C singletonStar)^j) * gradedSlot (k+1-j)).coeff 1) =
      if j < k then slot (k-1-j) * ((-singletonStar)^j * k.choose j) else 0 := by
    rw [show (k.choose j : TauRing) * (-C singletonStar)^j =
      C ((k.choose j : StarRing) * (-singletonStar)^j) by simp, coeff_C_mul]
    by_cases hj : j < k
    · simp [gradedSlot, show 2 ≤ k+1-j by omega, hj, show k+1-j-2 = k-1-j by omega]
      ring
    · simp [gradedSlot, show ¬ 2 ≤ k+1-j by omega, hj]
  simp_rw [term]
  rw [sum_range_succ, if_neg (lt_irrefl _), add_zero]
  rw [sum_congr rfl (fun j hj => if_pos (mem_range.mp hj))]
  rw [bareBlock_binomial]
  have rev (j : ℕ) (hj : j ∈ range k) : k - (k-1-j+1) = j ∧ k-1-j+1 = k-j := by
    have := mem_range.mp hj
    omega
  calc
    _ = ∑ j ∈ range k, slot (k-1-j) *
        ((-singletonStar) ^ (k-(k-1-j+1)) * (k.choose (k-1-j+1) : StarRing)) := by
      apply sum_congr rfl
      intro j hj
      rw [(rev j hj).1,(rev j hj).2,Nat.choose_symm (Nat.le_of_lt (mem_range.mp hj))]
    _ = _ := by
      rw [sum_range_reflect (fun j => slot j * ((-singletonStar)^(k-(j+1)) * (k.choose (j+1) : StarRing))) k]
      exact sum_subset (range_mono hk) (by
        intro j _ hj
        simp only [mem_range, not_lt] at hj
        simp [Nat.choose_eq_zero_of_lt (show k < j+1 by omega)])

end
end DiameterSix
