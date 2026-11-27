import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-! The blockwise change from ordinary forest coordinates to star coordinates.
There are k+1 core vertices and l original leaves in this block.
The linear functional may send each size monomial X^m to an independent
component variable, so the identities apply before any numerical evaluation. -/

namespace DiameterSix.StarTransform
open Polynomial Finset
noncomputable section
variable {R : Type*} [CommRing R]

/-- The polynomial which records all ordinary pendant-edge choices at a site. -/
def block (u : R) (k l : ℕ) : R[X] := X^(k+1)*(X+C u)^l

/-- One positive-order star of total size m+1. -/
def star (u : R) (m : ℕ) : R[X] := X*(X+C u)^m

theorem block_from_stars (u : R) (k l : ℕ) :
    ∑ j ∈ range (k+1), C ((k.choose j : R)*(-u)^j) * star u (k-j+l) = block u k l := by
  calc
    _ = (X*(X+C u)^l) * ∑ j ∈ range (k+1),
        (C (-u))^j * (X+C u)^(k-j) * (k.choose j : R[X]) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [star, map_mul, map_pow, map_natCast, pow_add]
      ring
    _ = _ := by
      rw [← add_pow, show C (-u) + (X+C u) = X by simp [add_comm, add_left_comm]]
      unfold block
      ring

theorem block_from_pendant_cuts (u : R) (k l : ℕ) :
    ∑ j ∈ range (l+1), C ((l.choose j : R)*u^j) * (X : R[X])^(k+1+(l-j)) =
      block u k l := by
  calc
    _ = X^(k+1) * ∑ j ∈ range (l+1),
        (C u)^j * X^(l-j) * (l.choose j : R[X]) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [map_mul, map_pow, map_natCast, pow_add]
      ring
    _ = _ := by rw [← add_pow, add_comm (C u), block]

/-- Applying any linear readout gives the exact local change of coordinates
used for each core forest block in the paper. -/
theorem block_change_of_coordinates (read : R[X] →ₗ[R] R) (u : R) (k l : ℕ) :
    ∑ j ∈ range (l+1), (l.choose j : R)*u^j * read (X^(k+1+(l-j))) =
      ∑ j ∈ range (k+1), (k.choose j : R)*(-u)^j * read (star u (k-j+l)) := by
  have h := congrArg read ((block_from_pendant_cuts u k l).trans (block_from_stars u k l).symm)
  simpa only [map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul] using h

private def componentRead (weight : ℕ → R) (n : ℕ) : R[X] →ₗ[R] R :=
  ∑ i ∈ range (n+1), (Polynomial.lcoeff R i).smulRight (weight i)

private theorem read_power (weight : ℕ → R) (n m : ℕ) (hm : m ≤ n) :
    componentRead weight n (X^m) = weight m := by
  simp [componentRead, LinearMap.smulRight_apply, coeff_X_pow, Finset.sum_ite_eq',
    Nat.lt_succ_of_le hm, smul_eq_mul]

/-- Z_(m+1) in independent ordinary component coordinates. -/
def starVariable (u : R) (weight : ℕ → R) (m : ℕ) : R :=
  ∑ j ∈ range (m+1), (m.choose j : R)*u^j * weight (1+(m-j))

private theorem read_star (weight : ℕ → R) (u : R) (n m : ℕ) (hm : m+1 ≤ n) :
    componentRead weight n (star u m) = starVariable u weight m := by
  have h := congrArg (componentRead weight n) (block_from_pendant_cuts u 0 m)
  simp only [map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul] at h
  rw [show block u 0 m = star u m by simp [block, star]] at h
  rw [← h, starVariable]
  apply sum_congr rfl
  intro j _
  rw [read_power weight n _ (by omega)]

/-- Ordinary dangling-leaf cuts equal the alternating sum of genuine star
coordinates for a connected core block. This specializes, for example, to
independent multivariate component variables and u equal to the singleton. -/
theorem ordinary_block_eq_star_block (weight : ℕ → R) (u : R) (k l : ℕ) :
    ∑ j ∈ range (l+1), (l.choose j : R)*u^j * weight (k+1+(l-j)) =
      ∑ j ∈ range (k+1), (k.choose j : R)*(-u)^j * starVariable u weight (k-j+l) := by
  let n := k+1+l
  have h := block_change_of_coordinates (componentRead weight n) u k l
  calc
    _ = ∑ j ∈ range (l+1), (l.choose j : R)*u^j *
          componentRead weight n (X^(k+1+(l-j))) := by
      apply sum_congr rfl
      intro j _
      rw [read_power weight n _ (by dsimp [n]; omega)]
    _ = _ := h.trans (by
      apply sum_congr rfl
      intro j _
      rw [read_star weight u n _ (by dsimp [n]; omega)])

end
end DiameterSix.StarTransform
