import DiameterSix.Reconstruction.CutsNormalize
import DiameterSix.LeafyTop

/-! Compare the symbolic highest coefficient at a leafy centre with the
polynomial evaluated by the bare-wing inverse. -/
namespace DiameterSix.Cuts
open Classical Finset Polynomial StarBlocks CoreStarCuts
open scoped BigOperators Polynomial
noncomputable section

/-- The central factor after extracting the star slot of the leafy centre.
The number `a` encodes the centre weight as `a+2`. -/
def leafyCentral (a k : ℕ) : StarRing :=
  ∑ j ∈ range (k+1), (k.choose j : StarRing) * (-singletonStar)^(k-j) *
    ∏ t ∈ range j, (singletonStar + rho (a+t))

private theorem slot_shift (a j : ℕ) :
    slot (a+j) = slot a * ∏ t ∈ range j, (singletonStar + rho (a+t)) := by
  unfold slot
  exact prod_range_add _ _ _

theorem starBlock_leafy (a k : ℕ) :
    (starBlock gradedSlot (k+1) (a+1)).coeff 1 = slot a * leafyCentral a k := by
  rw [starBlock, finset_sum_coeff, leafyCentral, mul_sum]
  have term (i : ℕ) (hi : i < k+1) :
      (((((k+1-1).choose i : TauRing) * (-gradedSlot 1)^i) * gradedSlot (k+1+(a+1)-i)).coeff 1) =
      slot a * ((k.choose (k-i) : StarRing) * (-singletonStar)^i *
        ∏ t ∈ range (k-i), (singletonStar + rho (a+t))) := by
    have he : k+1+(a+1)-i = a+(k-i)+2 := by omega
    rw [Nat.add_sub_cancel, gradedSlot_one, he, gradedSlot_add_two,
      show (k.choose i : TauRing) * (-C singletonStar)^i =
        C ((k.choose i : StarRing) * (-singletonStar)^i) by simp,
      coeff_C_mul,coeff_mul_X,coeff_C_zero,slot_shift,Nat.choose_symm (show i ≤ k by omega)]
    ring
  rw [← sum_range_reflect (fun j => slot a * ((k.choose j : StarRing) * (-singletonStar)^(k-j) *
    ∏ t ∈ range j, (singletonStar + rho (a+t)))) (k+1)]
  apply sum_congr rfl
  intro i hi
  have hlt := mem_range.mp hi
  simpa only [Nat.add_sub_cancel, show k-(k-i)=i by omega] using term i hlt

/-- The complete normalized expression after the common positive-vertex
slot product has been cancelled in the integral domain. -/
def symbolicLeafyLayer {s : ℕ} (a : ℕ) (F : Fin s → Multiset ℕ) : StarRing :=
  ∑ K : Finset (Fin s), leafyCentral a K.card *
    ∏ i ∈ Kᶜ, (singletonStar + C (((F i).map MvPolynomial.X).sum))

variable {I D L : Type*} [Fintype I] [Fintype D] [Fintype L]

theorem mixed_leafy_top {s a : ℕ} (site : D → Option I) (p : L → Option I ⊕ D)
    (h : Option I → ℕ) (m : D → ℕ) (hc : h none = a+1)
    (h₁ : ∀ o, (univ.filter fun l => p l = .inl o).card = h o)
    (h₂ : ∀ d, (univ.filter fun l => p l = .inr d).card = m d+1)
    (e : Fin s ≃ {i : I // i ∉ positiveWings h}) :
    (coreSum (core site) p (starBlock gradedSlot)).coeff (Fintype.card D + (positiveWings h).card + 1) =
      ((∏ d, slot (m d)) * positiveProduct h * slot a) *
        symbolicLeafyLayer a (fun x => siteFamily site m (e x).val) := by
  rw [normalized_mixed_top site p h m h₁ h₂ e,hc,symbolicLeafyLayer,
    mul_assoc ((∏ d, slot (m d)) * positiveProduct h) (slot a)]
  apply congrArg (((∏ d, slot (m d)) * positiveProduct h) * ·)
  rw [mul_sum]
  apply sum_congr rfl
  intro K _
  rw [starBlock_leafy,mul_assoc]
  congr 2
  apply prod_congr _ (fun _ _ => rfl)
  ext
  simp

/-- Evaluate the independent indeterminates at any of the nodes used by the
leafy-centre inverse. -/
def evalStars (z : ManyBareWeights.R) (r : ℕ → ManyBareWeights.R) : StarRing →+* ManyBareWeights.R :=
  Polynomial.eval₂RingHom (MvPolynomial.aeval (R := ℚ) r).toRingHom z

private theorem eval_u (z : ManyBareWeights.R) (r : ℕ → ManyBareWeights.R) :
    evalStars z r singletonStar = z := Polynomial.eval₂_X _ _

private theorem eval_rho (z : ManyBareWeights.R) (r : ℕ → ManyBareWeights.R) (j : ℕ) :
    evalStars z r (rho j) = r j := by
  simp [evalStars, rho]

private theorem eval_wingSum (z : ManyBareWeights.R) (r : ℕ → ManyBareWeights.R) (H : Multiset ℕ) :
    evalStars z r (C ((H.map MvPolynomial.X).sum)) = (H.map r).sum := by
  induction H using Multiset.induction_on with
  | empty => simp
  | cons a H ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,map_add,ih]
    rw [← show rho a = C (MvPolynomial.X a) from rfl,eval_rho]

/-- Evaluation of the symbolic layer gives precisely the observation in
`LeafyTop.weight_and_pools`, for arbitrary polynomial specializations. -/
theorem eval_symbolicLeafyLayer {s : ℕ} (a : ℕ) (F : Fin s → Multiset ℕ)
    (z : ManyBareWeights.R) (r : ℕ → ManyBareWeights.R) :
    evalStars z r (symbolicLeafyLayer a F) = LeafyTop.classified a F z r := by
  rw [symbolicLeafyLayer, map_sum, LeafyTop.classified]
  apply sum_congr (by ext; simp)
  intro K _
  have hk : K.card ≤ s := by simpa using K.card_le_univ
  rw [map_mul, map_prod, LeafyTop.centerBlock_binomial hk, leafyCentral, map_sum]
  simp only [map_mul, map_prod, map_pow, map_neg, map_natCast, map_add, eval_u, eval_rho, eval_wingSum]
  rfl

end
end DiameterSix.Cuts
