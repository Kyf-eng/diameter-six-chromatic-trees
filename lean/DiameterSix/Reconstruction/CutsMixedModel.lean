import DiameterSix.Reconstruction.CutsModel

/-! Group weights when the centre and wing roots can have direct original leaves. -/
namespace DiameterSix.Cuts
open Classical Finset
open scoped BigOperators
noncomputable section

/-- Original leaves at the trunk vertices lying in one component. -/
def directAt {I : Type*} [Fintype I] (h : Option I → ℕ) (J : Finset I) (w : Group J) :=
  ∑ a : Option I, if group J a = w then h a else 0

/-- The direct leaves belong to the trunk component whatever terminal edges
are retained. Terminal singleton components carry exactly their own leaves. -/
def fibreSumAt {A R : Type*} [Fintype A] [CommRing R] (k h : ℕ) (m : A → ℕ)
    (f : ℕ → ℕ → R) : R :=
  ∑ Q : Finset A, f (k + Q.card) (h + ∑ d ∈ Q, (m d + 1)) *
    ∏ d ∈ Qᶜ, f 1 (m d + 1)

@[simp] theorem fibreSumAt_zero {A R : Type*} [Fintype A] [CommRing R] (k : ℕ)
    (m : A → ℕ) (f : ℕ → ℕ → R) : fibreSumAt k 0 m f = fibreSum k m f := by
  simp only [fibreSumAt, fibreSum, Nat.zero_add]

end
end DiameterSix.Cuts
