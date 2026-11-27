import DiameterSix.StarLayer

/-!
# The contribution of the all-bare central block

This module starts with the sum over subsets of bare wing roots placed in the
central block. A linear functional on an auxiliary polynomial variable sends
its positive powers to the consecutive star slots and kills its constant
term. Applying it before or after shifting the auxiliary variable cancels
the binomial corrections for every possible size of that block.
-/

namespace DiameterSix.StarBlocks

open Finset DiameterSix.BareWings DiameterSix.StarLayer
open scoped BigOperators
noncomputable section

abbrev Rho := MvPolynomial ℕ ℚ
abbrev Star := Polynomial Rho
private abbrev u := (Polynomial.X : Star)

/-- Consecutive star-coordinate quotients Z_(j+2)/Z₂. -/
def slot (j : ℕ) : Star :=
  ∏ h ∈ range j, (u + Polynomial.C (MvPolynomial.X h))

private def blockMap (s : ℕ) : Polynomial Star →ₗ[Star] Star :=
  ∑ j ∈ range s, slot j • Polynomial.lcoeff Star (j+1)

private theorem blockMap_apply (s : ℕ) (p : Polynomial Star) :
    blockMap s p = ∑ j ∈ range s, slot j * p.coeff (j+1) := by
  simp [blockMap, LinearMap.sum_apply, Polynomial.lcoeff_apply, smul_eq_mul]

/-- The contribution of the all-bare block, divided by Z₂. With k bare
roots joined to the center, the purely singleton term is discarded. -/
def bareBlock (s k : ℕ) : Star :=
  blockMap s ((Polynomial.X - Polynomial.C u)^k)

/-- These are the original alternating binomial corrections, written with
the remaining positive power as the index. -/
theorem bareBlock_binomial (s k : ℕ) :
    bareBlock s k = ∑ j ∈ range s, slot j * ((-u)^(k-(j+1)) * k.choose (j+1)) := by
  rw [bareBlock, blockMap_apply, show (Polynomial.X - Polynomial.C u : Polynomial Star) =
    Polynomial.X + Polynomial.C (-u) by simp only [map_neg]; ring]
  simp only [Polynomial.coeff_X_add_C_pow]

private def wingSum (H : Multiset ℕ) : Rho := (H.map MvPolynomial.X).sum

/-- A subset J specifies the roots absorbed by the central all-bare block.
Each remaining root is isolated or joined to one of its own terminals. -/
def classifiedTop {s : ℕ} (F : Fin s → Multiset ℕ) : Star :=
  ∑ J : Finset (Fin s), bareBlock s J.card *
    ∏ i ∈ Jᶜ, (u + Polynomial.C (wingSum (F i)))

private theorem separate_blocks {s : ℕ} (F : Fin s → Multiset ℕ) :
    classifiedTop F = blockMap s
      (∏ i, (Polynomial.X + Polynomial.C (Polynomial.C (wingSum (F i)) : Star))) := by
  classical
  let left := (Polynomial.X - Polynomial.C u : Polynomial Star)
  let right := fun i => u + Polynomial.C (wingSum (F i))
  have hlin (i : Fin s) : Polynomial.X + Polynomial.C (Polynomial.C (wingSum (F i)) : Star) =
      left + Polynomial.C (right i) := by
    simp only [left, right, map_add]
    ring
  simp_rw [hlin]
  rw [Fintype.prod_add, map_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [Finset.prod_const, ← map_prod, mul_comm (left ^ _), ← Polynomial.smul_eq_C_mul,
    map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The exact subset sum, with every alternating all-bare-block correction,
equals the normalized triangular polynomial used by the recovery theorem. -/
theorem classifiedTop_eq {s : ℕ} (F : Fin s → Multiset ℕ) :
    classifiedTop F = topStarLayer F := by
  classical
  rw [separate_blocks, blockMap_apply]
  unfold topStarLayer newtonForm
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j+1 ≤ s := Finset.mem_range.mp hj
  have hj'' : j+1 ≤ (Finset.univ : Finset (Fin s)).card := by simpa using hj'
  rw [Finset.prod_X_add_C_coeff _ _ hj'']
  have heq : s - (j+1) = s - 1 - j := by omega
  simp only [Finset.card_univ, Fintype.card_fin, heq, starMoment, MvPolynomial.bind₁,
    MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X, slot, wingSum]

private theorem firstMoment_at_one {s : ℕ} (F : Fin s → Multiset ℕ) :
    MvPolynomial.eval (fun _ : ℕ => (1 : ℚ)) (starMoment F 1) =
      ((∑ i, (F i).card : ℕ) : ℚ) := by
  have hpool (H : Multiset ℕ) :
      MvPolynomial.eval (fun _ : ℕ => (1 : ℚ)) (wingSum H) = (H.card : ℚ) := by
    induction H using Multiset.induction_on with
    | empty => simp [wingSum]
    | cons k H ih => simpa [wingSum, add_comm] using congrArg (fun r : ℚ => 1 + r) ih
  simp only [starMoment, MvPolynomial.bind₁, MvPolynomial.esymm_one, map_sum,
    MvPolynomial.aeval_X, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => hpool (F i))

/-- With at least two bare wings, their total cluster count, hence the surplus
of the bare center, is already determined before the leafy wings are known. -/
theorem center_surplus_from_blocks {s : ℕ} (hs : 2 ≤ s) (F G : Fin s → Multiset ℕ)
    {a a' : ℕ} (hBlocks : classifiedTop F = classifiedTop G)
    (hBareTypes : a + ∑ i, (F i).card = a' + ∑ i, (G i).card) : a = a' := by
  simp only [classifiedTop_eq] at hBlocks
  have h1 := starMoments_from_top F G hBlocks 1 (by decide) (by omega)
  have hr := congrArg (MvPolynomial.eval (fun _ : ℕ => (1 : ℚ))) h1
  simp only [firstMoment_at_one, Nat.cast_inj] at hr
  omega

theorem recover_bare_from_blocks {s : ℕ} (hs : 0 < s)
    (F G : Fin s → Multiset ℕ) (C D : Multiset ℕ)
    (hBlocks : classifiedTop F = classifiedTop G)
    (hTotal : poolPoly C * totalWingProduct F = poolPoly D * totalWingProduct G)
    (hSteiner : poolPoly C * steinerWingProduct F = poolPoly D * steinerWingProduct G) :
    Finset.univ.val.map F = Finset.univ.val.map G ∧ C = D := by
  simp only [classifiedTop_eq] at hBlocks
  exact recover_pools_from_top_and_steiner hs F G C D hBlocks hTotal hSteiner

end
end DiameterSix.StarBlocks
