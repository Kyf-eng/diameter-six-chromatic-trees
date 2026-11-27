import DiameterSix.BareWings

/-!
# Newton interpolation in the top star layer

The coefficient ring contains independent variables for the different cluster
orders. The single polynomial variable is the singleton-star coordinate u.
The normalized top layer has the Newton basis with nodes -ρ₂,-ρ₃,… .
Evaluation at successive nodes and cancellation of a monic linear polynomial
recover the elementary functions even when the nodes specialize to equal values.
-/

namespace DiameterSix.StarLayer

open Finset DiameterSix.BareWings
open scoped BigOperators
noncomputable section

variable {R : Type*} [CommRing R]

/-- The coefficients are indexed by degree in the Newton basis. -/
def newtonForm (r a : ℕ → R) (s : ℕ) : Polynomial R :=
  ∑ j ∈ range s, (∏ h ∈ range j, (Polynomial.X + Polynomial.C (r h))) * Polynomial.C (a j)

private theorem newton_step (r a : ℕ → R) (s : ℕ) :
    newtonForm r a (s+1) = Polynomial.C (a 0) +
      (Polynomial.X + Polynomial.C (r 0)) *
        newtonForm (fun j => r (j+1)) (fun j => a (j+1)) s := by
  unfold newtonForm
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [range_zero, prod_empty, one_mul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.prod_range_succ']
  ring

theorem newton_coefficients_unique (s : ℕ) (r a b : ℕ → R)
    (h : newtonForm r a s = newtonForm r b s) :
    ∀ j < s, a j = b j := by
  induction s generalizing r a b with
  | zero => simp
  | succ s ih =>
    rw [newton_step, newton_step] at h
    have ha : a 0 = b 0 := by
      simpa using congrArg (Polynomial.eval (-(r 0))) h
    rw [ha, add_right_inj] at h
    have htail := (Polynomial.monic_X_add_C (r 0)).isRegular.left h
    intro j hj
    cases j with
    | zero => exact ha
    | succ j =>
      exact ih _ _ _ htail j (Nat.lt_of_succ_lt_succ hj)

/-- A cluster with h+2 vertices corresponds to variable X h. Its slot in the
Newton basis is u + ρ_(h+2), starting with u + ρ₂. -/
def topStarLayer {s : ℕ} (F : Fin s → Multiset ℕ) : Polynomial (MvPolynomial ℕ ℚ) :=
  newtonForm MvPolynomial.X (fun j => starMoment F (s-1-j)) s

theorem starMoments_from_top {s : ℕ} (F G : Fin s → Multiset ℕ)
    (h : topStarLayer F = topStarLayer G) :
    ∀ j, 0 < j → j < s → starMoment F j = starMoment G j := by
  intro j hj hj'
  have hidx : s - 1 - j < s := by omega
  have hjj : s - 1 - (s - 1 - j) = j := by omega
  have hcoeff := newton_coefficients_unique s MvPolynomial.X _ _ h (s-1-j) hidx
  simpa [hjj] using hcoeff

/-- The normalized top star layer and the two ordinary polynomial products
recover the remaining bare wings and the center after the leafy wings have
been recovered and cancelled. No distinctness hypotheses are needed. -/
theorem recover_pools_from_top_and_steiner {s : ℕ} (hs : 0 < s)
    (F G : Fin s → Multiset ℕ) (C D : Multiset ℕ)
    (hTop : topStarLayer F = topStarLayer G)
    (hTotal : poolPoly C * totalWingProduct F = poolPoly D * totalWingProduct G)
    (hSteiner : poolPoly C * steinerWingProduct F = poolPoly D * steinerWingProduct G) :
    Finset.univ.val.map F = Finset.univ.val.map G ∧ C = D :=
  recover_bare_and_center hs F G C D (starMoments_from_top F G hTop) hTotal hSteiner

end
end DiameterSix.StarLayer
