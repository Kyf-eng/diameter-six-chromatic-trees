import DiameterSix.Polynomial
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! A concrete coefficient field for every slope. The variable in the
cluster signature is sent to y^k and the pole is ζ/y^a. -/
namespace DiameterSix.Slope
open Polynomial
open scoped Polynomial
noncomputable section

abbrev PoleField := RatFunc ℂ
private def expanded (k : ℕ) : ℚ[X] →+* PoleField :=
  (algebraMap ℂ[X] PoleField).comp
    ((Polynomial.expand ℂ k).toRingHom.comp (Polynomial.mapRingHom (algebraMap ℚ ℂ)))

private theorem expanded_inj {k : ℕ} (hk : 0 < k) : Function.Injective (expanded k) :=
  (IsFractionRing.injective ℂ[X] PoleField).comp
    ((Polynomial.expand_injective hk).comp (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective))

def slopeEmbed {k : ℕ} (hk : 0 < k) : RatFunc ℚ →+* PoleField :=
  IsFractionRing.lift (expanded_inj hk)

theorem slopeEmbed_X {k : ℕ} (hk : 0 < k) :
    slopeEmbed hk RatFunc.X = (RatFunc.X : PoleField)^k := by
  rw [← RatFunc.algebraMap_X, slopeEmbed, IsFractionRing.lift_algebraMap]
  simp [expanded, Polynomial.expand_X]

def pole (k a : ℕ) : PoleField :=
  RatFunc.C (Complex.exp (2*Real.pi*Complex.I/k)) / RatFunc.X^a

theorem resonant_iff {k : ℕ} (hk : 0 < k) (a m e : ℕ) :
    (pole k a)^m * (slopeEmbed hk RatFunc.X)^e = 1 ↔ k*e = a*m ∧ k ∣ m := by
  rw [slopeEmbed_X]
  exact slope_source_iff (Complex.isPrimitiveRoot_exp k hk.ne') a m e

theorem z_pow_ne_one {K : Type*} [Field K] (emb : RatFunc ℚ →+* K) (j : ℕ) :
    (emb RatFunc.X)^(j+1) ≠ 1 := by
  intro he
  have hp : (X : ℚ[X])^(j+1) = 1 := by
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    apply emb.injective
    simpa only [map_one, map_pow, RatFunc.algebraMap_X] using he
  have := congrArg Polynomial.natDegree hp
  simp at this

end
end DiameterSix.Slope
