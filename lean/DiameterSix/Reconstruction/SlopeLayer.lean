import DiameterSix.Reconstruction.SlopeObservation

/-! Take the first nonzero possible coefficient of the two centre-conditioned
products at a slope. The nonresonant wings enter only through their types. -/
namespace DiameterSix.Slope
open Classical Polynomial
open scoped Polynomial BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def mon (z x : K) (w : Wing) := x^w.2.card*z^w.1

def rootAt (z η α : K) (w : Wing) :=
  (α-(η-1)*(w.2.map (residue z)).sum)/(w.2.card : K)

def scale (w : Wing) : K := -(w.2.card : K)

omit [CharZero K] in
private theorem cc_variableX (x : K) : PowerSeries.constantCoeff K[X] (variableX x) = C x := by
  simp [variableX,pert,PC,const]

omit [CharZero K] in
private theorem cc_factor (z x : K) (η α : Series K) (w : Wing) :
    PowerSeries.constantCoeff K[X] (leftFactor z x η α w) = C (1-mon z x w) := by
  simp [leftFactor,(ratio_jet z η w.2).1,cc_variableX,const,PC,mon]

private theorem factor_jet (z x : K) (α : Series K) (α₀ : K)
    (hc : PowerSeries.constantCoeff K[X] α = C α₀) (w : Wing)
    (hres : mon z x w = 1) (hk : 0 < w.2.card) :
    PowerSeries.constantCoeff K[X] (leftFactor z x (variableEta z x) α w) = 0 ∧
    PowerSeries.coeff K[X] 1 (leftFactor z x (variableEta z x) α w) =
      C (scale w) * (X - C (rootAt z (z/x) α₀ w)) := by
  let η := variableEta z x
  have part : variableX x^w.2.card * const z^w.1 = pert X^w.2.card := by
    simp only [variableX,mul_pow]
    rw [mul_right_comm,←map_pow,←map_pow,←map_pow,←map_pow,←map_mul,←map_mul]
    change const (mon z x w) * _ = _
    rw [hres]
    simp [const,PC]
  have left : leftFactor z x η α w =
      1-(1-T*α)*(pert X)^w.2.card * poolRatio z η w.2 := by rw [leftFactor,part]
  obtain ⟨h0,h1⟩ := ratio_jet z η w.2
  obtain ⟨n0,n1⟩ := resonantWingFirst α (poolRatio z η w.2) X w.2.card h0
  rw [left]
  refine ⟨n0,?_⟩
  have neq : (w.2.card : K) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have rr : (w.2.card : K) * rootAt z (z/x) α₀ w =
      α₀-((z/x)-1)*(w.2.map (residue z)).sum := by
    unfold rootAt
    field_simp
  have rrp := congrArg (C : K → K[X]) rr
  simp only [map_mul,map_sub,map_one,map_natCast] at rrp
  rw [n1,hc,h1,constantEta]
  simp only [scale,map_neg,map_natCast]
  linear_combination -rrp

def outsideConstant (z x : K) (other : Multiset Wing) : K :=
  (other.map (fun w => 1-mon z x w)).prod

omit [CharZero K] in
private theorem outside_cc (z x : K) (η α : Series K) (other : Multiset Wing) :
    PowerSeries.constantCoeff K[X] ((other.map (leftFactor z x η α)).prod) =
      C (outsideConstant z x other) := by
  simp only [outsideConstant,map_multiset_prod,Multiset.map_map,Function.comp_def,cc_factor]

/-- After factoring out the nonresonant constants and the scales -kᵢ,
the coefficient is the shifted polynomial operator, with all previously
identified larger multiples retained. -/
theorem local_measurement (z x : K) (d : ℕ) (p : Multiset ℕ) (other hits : Multiset Wing)
    (h : ∀ w ∈ hits, mon z x w = 1 ∧ 0 < w.2.card)
    (kl kr u : Multiset K) (δ : K)
    (hL : hits.map (rootAt z (z/x) 1) = kl + u)
    (hR : hits.map (rootAt z (z/x) (z/x)) = kr + u.map (fun a => a+δ)) :
    PowerSeries.coeff K[X] hits.card (normalized z x d p (other+hits)) =
      C (outsideConstant z x other) * C ((hits.map (scale (K := K))).prod) *
      twoColourOperator (wingPolynomial kl) (wingPolynomial kr) (x^d) δ (wingPolynomial u) := by
  let η := variableEta z x
  let L := leftFactor z x η 1
  let R := leftFactor z x η η
  let A := (other.map L).prod
  let B := ((1-T)*variableX x^d*poolRatio z η p)*(other.map R).prod
  have hA : PowerSeries.constantCoeff K[X] A = C (outsideConstant z x other) :=
    outside_cc _ _ _ _ _
  have hB : PowerSeries.constantCoeff K[X] B = C (x^d) * PowerSeries.constantCoeff K[X] A := by
    simp only [B,R,map_mul,map_sub,map_one,PowerSeries.constantCoeff_X,sub_zero,one_mul,map_pow,
      cc_variableX,(ratio_jet z η p).1,mul_one,outside_cc,hA]
  have eq := twoColourTaylorLayer hits A B L R scale (rootAt z (z/x) 1) (rootAt z (z/x) (z/x))
    kl kr u (x^d) δ
    (fun w hw => factor_jet z x 1 1 (by simp) w (h w hw).1 (h w hw).2)
    (fun w hw => factor_jet z x η (z/x) (constantEta _ _) w (h w hw).1 (h w hw).2) hL hR hB
  rw [hA] at eq
  convert eq using 2
  simp only [normalized,A,B,L,R,η,Multiset.map_add,Multiset.prod_add,mul_assoc]

end
end DiameterSix.Slope
