import DiameterSix.Reconstruction.SlopeData
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing

/-! Expand at x = x₀(1+v t), taking coefficients in K[v]. Every normalized
cluster factor is a power series unit with constant coefficient one. -/
namespace DiameterSix.Slope
open Classical Polynomial
open scoped BigOperators Polynomial
noncomputable section
variable {K : Type*} [Field K]

abbrev Series (K : Type*) [Field K] := PowerSeries K[X]
abbrev T : Series K := PowerSeries.X
abbrev PC (p : K[X]) : Series K := PowerSeries.C _ p
abbrev const (a : K) : Series K := PC (C a)
abbrev pert (p : K[X]) : Series K := 1 + T * PC p

private def invPert (p : K[X]) := PowerSeries.invOfUnit (pert p) 1
private theorem invPert_mul (p : K[X]) : invPert p * pert p = 1 :=
  PowerSeries.invOfUnit_mul _ _ (by simp)
private theorem cc_invPert (p : K[X]) : PowerSeries.constantCoeff _ (invPert p) = 1 := by
  simp [invPert,PowerSeries.constantCoeff_invOfUnit]

def variableX (x : K) : Series K := const x * pert X
def variableEta (z x : K) : Series K := const (z/x) * invPert X

theorem eta_times_x (z x : K) (hx : x ≠ 0) : variableEta z x * variableX x = const z := by
  unfold variableEta variableX
  rw [mul_mul_mul_comm, invPert_mul,mul_one,←map_mul,←map_mul,div_mul_cancel₀ _ hx]

theorem constantEta (z x : K) : PowerSeries.constantCoeff _ (variableEta z x) = C (z/x) := by
  simp [variableEta,cc_invPert]

def residue (z : K) (j : ℕ) := z^(j+1)/(1-z^(j+1))

def clusterRatio (z : K) (η : Series K) (j : ℕ) : Series K :=
  (1 + T*η*const (residue z j)) * invPert (C (residue z j))

private theorem clusterRatio_spec (z : K) (η : Series K) (j : ℕ) :
    clusterRatio z η j * pert (C (residue z j)) = 1+T*η*const (residue z j) := by
  rw [clusterRatio,mul_assoc,invPert_mul,mul_one]

def poolRatio (z : K) (η : Series K) (pool : Multiset ℕ) : Series K :=
  (pool.map (clusterRatio z η)).prod

/-- The first jet depends on the entire pool through the sum of its rational
signatures. Repeated orders occur with their multiplicities. -/
theorem ratio_jet (z : K) (η : Series K) (pool : Multiset ℕ) :
    PowerSeries.constantCoeff _ (poolRatio z η pool) = 1 ∧
      PowerSeries.coeff _ 1 (poolRatio z η pool) =
        (PowerSeries.constantCoeff _ η - 1) * C ((pool.map (residue z)).sum) := by
  let br := fun b : K[X] => (1+T*η*PC b) * invPert b
  have spec (b : K[X]) : br b * pert b = 1+T*η*PC b := by
    dsimp only [br]
    rw [mul_assoc,invPert_mul,mul_one]
  have h := wingRatioFirst (pool.map (fun j => C (residue z j))) η br (fun b _ => spec b)
  simpa only [poolRatio,Multiset.map_map,Function.comp_def,br,clusterRatio,map_multiset_sum]
    using h

private theorem cluster_times (z : K) (η : Series K) (j : ℕ) (hz : z^(j+1) ≠ 1) :
    (1-(1-T)*const z^(j+1)) * clusterRatio z η j =
      1-(1-T*η)*const z^(j+1) := by
  let a := z^(j+1)
  have nz : 1-a ≠ 0 := sub_ne_zero.mpr hz.symm
  have br : (1-a) * residue z j = a := by
    change (1-a)*(a/(1-a)) = a
    field_simp
  have hb : const (1-a) * const (residue z j) = const a := by
    rw [←map_mul,←map_mul,br]
  have hp : const z^(j+1) = const a := by simp only [a,const,PC,map_pow]
  rw [hp]
  have factor : 1-(1-T)*const a = const (1-a) * pert (C (residue z j)) := by
    change _ = const (1-a) * (1+T*const (residue z j))
    rw [mul_add,mul_one,mul_left_comm _ T,hb]
    simp only [const,PC,map_sub,map_one]
    ring
  rw [factor,mul_assoc,mul_comm (pert (C (residue z j))) (clusterRatio z η j),clusterRatio_spec,mul_add,mul_one,
    mul_left_comm _ (T*η),hb]
  simp only [const,PC,map_sub,map_one]
  ring

private theorem product_ratio (z : K) (η : Series K) (p : Multiset ℕ) (hz : ∀ j, z^(j+1) ≠ 1) :
    product p (const z) T 1 * poolRatio z η p = product p (const z) T η := by
  induction p using Multiset.induction_on with
  | empty => simp [product,poolRatio]
  | cons j p ih =>
    simp only [product,poolRatio,Multiset.map_cons,Multiset.prod_cons, mul_one] at ih ⊢
    rw [mul_mul_mul_comm, cluster_times z η j (hz j),ih]

def leftFactor (z x : K) (η α : Series K) (w : Wing) : Series K :=
  1 - (1-T*α) * (variableX x ^ w.2.card * const z ^ w.1) * poolRatio z η w.2

def normalized (z x : K) (d : ℕ) (pool : Multiset ℕ) (W : Multiset Wing) : Series K :=
  let η := variableEta z x
  (W.map (leftFactor z x η 1)).prod -
    (1-T) * variableX x^d * poolRatio z η pool * (W.map (leftFactor z x η η)).prod

def totalPool (p : Multiset ℕ) (W : Multiset Wing) : Multiset ℕ := p+(W.map Prod.snd).sum

private theorem branch_ratio (z x : K) (η α : Series K) (w : Wing) (hz : ∀ j, z^(j+1) ≠ 1) :
    branch w (variableX x) (const z) T η α =
      product w.2 (const z) T 1 * leftFactor z x η α w := by
  rw [branch,leftFactor,←product_ratio z η w.2 hz]
  ring

private theorem allDen (z : K) (p : Multiset ℕ) (W : Multiset Wing) :
    product (totalPool p W) (const z) T 1 =
      product p (const z) T 1 * (W.map fun w => product w.2 (const z) T 1).prod := by
  have join (a b : Multiset ℕ) : product (a+b) (const z) T 1 =
      product a (const z) T 1 * product b (const z) T 1 := by simp [product]
  induction W using Multiset.induction_on with
  | empty => simp [totalPool]
  | cons w W ih =>
    simp only [totalPool,Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons] at ih ⊢
    rw [← add_left_comm, join,ih]
    ring

theorem twoProducts_normalized (z x : K) (d : ℕ) (p : Multiset ℕ) (w : Multiset Wing)
    (hz : ∀ j, z^(j+1) ≠ 1) :
    twoProducts 0 d p w (variableX x) (const z) T (variableEta z x) =
      product (totalPool p w) (const z) T 1 * normalized z x d p w := by
  simp only [twoProducts,pow_zero,mul_one,normalized,branch_ratio z x _ _ _ hz,
    Multiset.prod_map_mul, allDen]
  rw [←product_ratio z (variableEta z x) p hz]
  ring

theorem denominator_ne (z : K) (p : Multiset ℕ) (hz : ∀ j, z^(j+1) ≠ 1) :
    product p (const z) T 1 ≠ 0 := by
  intro h
  have cc := congrArg (PowerSeries.constantCoeff K[X]) h
  simp only [product,map_multiset_prod,Multiset.map_map,Function.comp_def,map_sub,map_one,map_mul,
    PowerSeries.constantCoeff_X,zero_mul,sub_zero,map_pow,PowerSeries.constantCoeff_C,
    one_mul,map_zero] at cc
  obtain ⟨j,_,he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp cc)
  exact hz j (C_injective (by simpa only [map_pow,map_one] using (sub_eq_zero.mp he).symm :
    (C (z^(j+1)) : K[X]) = C 1))

end
end DiameterSix.Slope
