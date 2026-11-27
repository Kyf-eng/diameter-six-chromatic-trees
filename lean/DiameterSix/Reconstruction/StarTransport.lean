import DiameterSix.Reconstruction.StarFactors
import Mathlib.RingTheory.Localization.FractionRing

/-! Transport star evaluations through the ordinary cut table. An explicit
leaf extension can be used to compute the polynomial on the original
vertex set, including when its core has bare vertices. -/

namespace DiameterSix
open Classical Finset SimpleGraph Graph CoreStarCuts
noncomputable section

variable {V U L W : Type*} [Fintype V] [Fintype U] [Fintype L] [Fintype W]

private theorem map_core_star {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (T : SimpleGraph U) (p : L → U) (z : ℕ → R) :
    φ (coreSum T p (starBlock z)) = coreSum T p (starBlock (φ ∘ z)) := by
  unfold coreSum blocks
  simp only [map_sum, map_prod, starBlock, map_mul, map_natCast, map_pow, map_neg, Function.comp_apply]

/-- Compute the actual pruned-graph sum from an isomorphic leaf extension,
in particular over the polynomial ring carrying τ, u and all the ρ's. -/
theorem pruned_eq_model {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (G : SimpleGraph V) (g : G.IsTree) (ng : 2 < Fintype.card V)
    (T : SimpleGraph U) (p : L → U) (e : attachLeaves T p ≃g G) (z : ℕ → R) :
    coreSum (prunedGraph G) (originalParent G g.isConnected ng) (starBlock z) =
      coreSum T p (starBlock z) := by
  have h : (attachLeaves T p).IsTree :=
    ⟨e.connected_iff.mpr g.isConnected, fun _ w hw =>
      g.IsAcyclic (w.map e.toHom) ((Walk.map_isCycle_iff_of_injective e.injective).mpr hw)⟩
  apply IsFractionRing.injective R (FractionRing R)
  rw [map_core_star, map_core_star, ← ordinaryAtStars_pruned G g ng, ← ordinaryAtStars_attach T p h]
  have eq := cutShapes_eq_of_signedPowerCoeff_eq
    (signedPowerCoeff_eq_of_ordinaryCSFEq h g (ordinaryCSFEq_of_iso e))
  rw [ordinaryAtStars, ordinaryAtStars, eq]

theorem graded_pruned_eq_of_csf (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree)
    (h : H.IsTree) (ng : 2 < Fintype.card V) (nh : 2 < Fintype.card W)
    (hx : OrdinaryCSFEq G H) :
    coreSum (prunedGraph G) (originalParent G g.isConnected ng) (starBlock gradedSlot) =
      coreSum (prunedGraph H) (originalParent H h.isConnected nh) (starBlock gradedSlot) := by
  have eq := pruned_starPolynomial_eq_of_ordinaryCSFEq G H g h ng nh hx
  let φ := (MvPolynomial.aeval (R := ℚ) gradedSlot).toRingHom
  have he : φ ∘ (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) = gradedSlot := by
    funext n
    simp [φ]
  have left := map_core_star (R := MvPolynomial ℕ ℚ) (S := TauRing) φ (prunedGraph G) (originalParent G g.isConnected ng) (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)
  have right := map_core_star (R := MvPolynomial ℕ ℚ) (S := TauRing) φ (prunedGraph H) (originalParent H h.isConnected nh) (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)
  rw [he] at left right
  exact left.symm.trans ((congrArg φ eq).trans right)

end
end DiameterSix
