import DiameterSix.Reconstruction.FibreCoefficient

/-! Multiply the top coefficients on the independent groups of a retained
trunk. The common product contains each terminal occurrence once. -/

namespace DiameterSix
open Classical Finset Polynomial StarBlocks CoreStarCuts Cuts
open scoped Polynomial BigOperators
noncomputable section
variable {I D : Type*} [Fintype I] [Fintype D]

def siteFamily [DecidableEq I] (site : D → Option I) (m : D → ℕ) (i : I) : Multiset ℕ :=
  univ.val.map fun d : {d // site d = some i} => m d.val

theorem coeff_prod_bounds {A R : Type*} [CommSemiring R] (U : Finset A)
    (f : A → Polynomial R) (n : A → ℕ) (h : ∀ i ∈ U, (f i).natDegree ≤ n i) :
    (∏ i ∈ U, f i).coeff (∑ i ∈ U, n i) = ∏ i ∈ U, (f i).coeff (n i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    rw [prod_insert ha, sum_insert ha, prod_insert ha, coeff_mul_add_eq_of_natDegree_le,
      ih (fun i hi => h i (mem_insert_of_mem hi))]
    · exact h a (mem_insert_self _ _)
    · exact (natDegree_prod_le ..).trans (sum_le_sum fun i hi => h i (mem_insert_of_mem hi))

omit [Fintype I] in
theorem group_some_iff (J : Finset I) (i : {i : I // i ∉ J}) (v : Option I) :
    group J v = some i ↔ v = some i.val := by
  cases v with
  | none => simp [group]
  | some a =>
    by_cases h : a ∈ J
    · simp [group, h]
      rintro rfl
      exact i.property h
    · simp [group, h, Subtype.ext_iff]

private def outsideEquiv (site : D → Option I) (J : Finset I) (i : {i : I // i ∉ J}) :
    Fibre site J (some i) ≃ {d : D // site d = some i.val} :=
  Equiv.subtypeEquivRight fun d => group_some_iff J i (site d)

omit [Fintype I] in
theorem outside_sum [DecidableEq I] (site : D → Option I) (m : D → ℕ) (J : Finset I)
    (i : {i : I // i ∉ J}) :
    (∑ d : Fibre site J (some i), rho (m d.val)) =
      C (((siteFamily site m i.val).map MvPolynomial.X).sum) := by
  rw [show C (((siteFamily site m i.val).map MvPolynomial.X).sum) =
    ∑ d : {d // site d = some i.val}, rho (m d.val) by
      simp only [siteFamily, Finset.sum, map_multiset_sum, Multiset.map_map, Function.comp_def, rho]]
  exact (outsideEquiv site J i).sum_comp (fun d => rho (m d.val))

private theorem fixed_trunk_coeff {b : ℕ} (site : D → Option (Fin b)) (m : D → ℕ)
    (J : Finset (Fin b)) :
    (∏ w : Cuts.Group J, fibreSum (base J w) (fun d : Fibre site J w => m d.val)
      (starBlock gradedSlot)).coeff (Fintype.card D + 1) =
      (∏ d, slot (m d)) * (bareBlock b J.card *
        ∏ i ∈ Jᶜ, (singletonStar + C (((siteFamily site m i).map MvPolynomial.X).sum))) := by
  let n := fun w : Cuts.Group J => Fintype.card (Fibre site J w) + if w = none then 1 else 0
  let f := fun w : Cuts.Group J => fibreSum (base J w) (fun d : Fibre site J w => m d.val) (starBlock gradedSlot)
  let Z := fun w : Cuts.Group J => ∏ d : Fibre site J w, slot (m d.val)
  let g : Cuts.Group J → StarRing
    | none => bareBlock b J.card
    | some i => singletonStar + C (((siteFamily site m i.val).map MvPolynomial.X).sum)
  have ns : ∑ w, n w = Fintype.card D + 1 := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (termSite site J))
    rw [Fintype.card_sigma] at h
    simp [n, sum_add_distrib,h]
  have bound (w) : (f w).natDegree ≤ n w := by
    cases w with
    | none => simpa [f, n, base] using central_fibre_degree (fun d : Fibre site J none => m d.val) J.card
    | some i => simpa [f, n, base] using wing_fibre_degree (fun d : Fibre site J (some i) => m d.val)
  have at_top (w) : (f w).coeff (n w) = Z w * g w := by
    cases w with
    | none =>
      have hk : J.card ≤ b := by simpa using J.card_le_univ
      simpa [f, n, base, Z,g] using central_fibre_coeff (fun d : Fibre site J none => m d.val) hk
    | some i =>
      simpa [f, n, base, Z, g, ← outside_sum site m J i] using wing_fibre_coeff (fun d : Fibre site J (some i) => m d.val)
  have zp : ∏ w, Z w = ∏ d, slot (m d) := by
    change (∏ w, ∏ d : Fibre site J w, slot (m d.val)) = _
    rw [← Fintype.prod_sigma (fun d : Σ w, Fibre site J w => slot (m d.2.val))]
    exact (Equiv.sigmaFiberEquiv (termSite site J)).prod_comp (fun d => slot (m d))
  have gp : ∏ w, g w = bareBlock b J.card *
      ∏ i ∈ Jᶜ, (singletonStar + C (((siteFamily site m i).map MvPolynomial.X).sum)) := by
    rw [Fintype.prod_option]
    apply congrArg (bareBlock b J.card * ·)
    exact (prod_subtype (p := fun i => i ∉ J) Jᶜ (fun i => mem_compl)
      (fun i => singletonStar + C (((siteFamily site m i).map MvPolynomial.X).sum))).symm
  change (∏ w, f w).coeff _ = _
  rw [← ns, coeff_prod_bounds _ _ _ (fun w _ => bound w)]
  simp only [at_top, prod_mul_distrib, zp, gp]

/-- The sum over all retained trunk choices gives exactly the classified
layer, including all multiplicities of the labelled terminal vertices. -/
theorem grouped_top {b : ℕ} (site : D → Option (Fin b)) (m : D → ℕ) :
    (∑ J : Finset (Fin b), ∏ w : Cuts.Group J,
      fibreSum (base J w) (fun d : Fibre site J w => m d.val) (starBlock gradedSlot)).coeff
        (Fintype.card D+1) =
      (∏ d, slot (m d)) * classifiedTop (siteFamily site m) := by
  rw [finset_sum_coeff, classifiedTop, mul_sum]
  exact sum_congr rfl fun J _ => fixed_trunk_coeff site m J

end
end DiameterSix
