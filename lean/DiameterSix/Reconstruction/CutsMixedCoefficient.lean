import DiameterSix.Reconstruction.Cuts
import DiameterSix.Reconstruction.GroupedCoefficient

/-! The top-degree cut classification with arbitrary direct leaves at the
centre and wing roots. Trunk edges to a leafy wing never contribute at the
displayed degree. The centre may itself be bare or leafy. -/

namespace DiameterSix.Cuts
open Classical Finset Polynomial StarBlocks CoreStarCuts
open scoped Polynomial BigOperators
noncomputable section

variable {A I D L : Type*} [Fintype A] [Fintype I] [Fintype D] [Fintype L]

private abbrev weightedTerm (k h : ℕ) (m : A → ℕ) (Q : Finset A) : TauRing :=
  starBlock gradedSlot (k + Q.card) (h + ∑ d ∈ Q, (m d+1)) *
    ∏ d ∈ Qᶜ, starBlock gradedSlot 1 (m d+1)

private theorem weighted_monomial (k h : ℕ) (m : A → ℕ) (Q : Finset A) :
    weightedTerm k h m Q = C (∏ d ∈ Qᶜ, slot (m d)) *
      starBlock gradedSlot (k+Q.card) (h+∑ d ∈ Q, (m d+1)) * X^(Qᶜ.card) := by
  simp only [weightedTerm, starBlock_terminal, prod_mul_distrib, prod_const, ← map_prod]
  ring

private theorem weighted_bound (k h : ℕ) (m : A → ℕ) (Q : Finset A) :
    (weightedTerm k h m Q).natDegree ≤ 1 + Qᶜ.card := by
  rw [weighted_monomial]
  exact natDegree_mul_le.trans (Nat.add_le_add
    ((natDegree_C_mul_le _ _).trans (starBlock_degree _ _)) (natDegree_X_pow_le _))

theorem direct_fibre_degree (k h : ℕ) (m : A → ℕ) :
    (fibreSumAt k h m (starBlock gradedSlot)).natDegree ≤ Fintype.card A + 1 := by
  unfold fibreSumAt
  apply natDegree_sum_le_of_forall_le
  intro Q _
  exact (weighted_bound k h m Q).trans (by have := Q.card_add_card_compl; omega)

/-- At capacity one above the terminal count, every terminal edge at this
component is cut, for arbitrary direct mass and arbitrary trunk size. -/
theorem direct_fibre_coeff (k h : ℕ) (m : A → ℕ) :
    (fibreSumAt k h m (starBlock gradedSlot)).coeff (Fintype.card A + 1) =
      (∏ d, slot (m d)) * (starBlock gradedSlot k h).coeff 1 := by
  change (∑ Q : Finset A, weightedTerm k h m Q).coeff _ = _
  rw [finset_sum_coeff, sum_eq_single (∅ : Finset A)]
  · rw [weighted_monomial]
    simp only [compl_empty, card_univ, card_empty, Nat.add_zero, sum_empty]
    rw [Nat.add_comm, coeff_mul_X_pow, coeff_C_mul]
  · intro Q _ hn
    have hc := Q.card_add_card_compl
    have hp := (nonempty_iff_ne_empty.mpr hn).card_pos
    exact coeff_eq_zero_of_natDegree_lt ((weighted_bound k h m Q).trans_lt (by omega))
  · simp

/-- Positive entries count direct original leaves at the individual wing roots. -/
def positiveWings (h : Option I → ℕ) : Finset I := univ.filter (fun i => 0 < h (some i))

def armFactor (site : D → Option I) (h : Option I → ℕ) (m : D → ℕ) (i : I) : StarRing :=
  if h (some i) = 0 then singletonStar + C (((siteFamily site m i).map MvPolynomial.X).sum)
    else slot (h (some i)-1)

private theorem direct_outside (h : Option I → ℕ) (J : Finset I) (i : {i // i ∉ J}) :
    directAt h J (some i) = h (some i.val) := by
  rw [directAt, sum_eq_single (some i.val)]
  · exact if_pos ((group_some_iff J i _).2 rfl)
  · intro a _ ha
    exact if_neg fun hg => ha ((group_some_iff J i _).1 hg)
  · simp

private theorem direct_center (h : Option I → ℕ) (J : Finset I) (hj : Disjoint J (positiveWings h)) :
    directAt h J none = h none := by
  have zero (i : I) : (if group J (some i) = none then h (some i) else 0) = 0 := by
    by_cases hi : i ∈ J
    · have hn := (Finset.disjoint_left.mp hj hi : i ∉ positiveWings h)
      have hz : h (some i) = 0 := by simpa [positiveWings] using hn
      simp [group, hi, hz]
    · simp [group, hi]
  rw [directAt, Fintype.sum_option]
  simp only [zero, sum_const_zero, add_zero, show group J (none : Option I) = none from rfl, if_true]

private theorem extra_sum (h : Option I → ℕ) (J : Finset I)
    (extra : Group J → ℕ) (h₀ : extra none = 1)
    (h₁ : ∀ i, extra (some i) = if 0 < h (some i.val) then 1 else 0) :
    ∑ w, extra w = (positiveWings h \ J).card + 1 := by
  rw [Fintype.sum_option, h₀]
  simp only [h₁]
  rw [Nat.add_comm]
  apply congrArg (· + 1)
  rw [← sum_subtype Jᶜ (fun i => mem_compl) (fun i => if 0 < h (some i) then 1 else 0),
    ← Finset.card_filter]
  congr 1
  ext i
  simp [positiveWings, and_comm]

private theorem fixed_mixed (site : D → Option I) (h : Option I → ℕ)
    (m : D → ℕ) (J : Finset I) :
    (∏ w : Group J, fibreSumAt (base J w) (directAt h J w) (fun d : Fibre site J w => m d.val)
      (starBlock gradedSlot)).coeff (Fintype.card D + (positiveWings h).card + 1) =
      if Disjoint J (positiveWings h) then
        (∏ d, slot (m d)) * ((starBlock gradedSlot (J.card+1) (h none)).coeff 1 *
          ∏ i ∈ Jᶜ, armFactor site h m i)
      else 0 := by
  let extra : Group J → ℕ
    | none => 1
    | some i => if 0 < h (some i.val) then 1 else 0
  let n := fun w : Group J => Fintype.card (Fibre site J w) + extra w
  let f := fun w : Group J => fibreSumAt (base J w) (directAt h J w) (fun d : Fibre site J w => m d.val)
    (starBlock gradedSlot)
  let Z := fun w : Group J => ∏ d : Fibre site J w, slot (m d.val)
  let g : Group J → StarRing
    | none => (starBlock gradedSlot (J.card+1) (h none)).coeff 1
    | some i => armFactor site h m i.val
  have sum_n : ∑ w, n w = Fintype.card D + (positiveWings h \ J).card + 1 := by
    have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv (termSite site J))
    rw [Fintype.card_sigma] at hc
    rw [show (∑ w, n w) = (∑ w, Fintype.card (Fibre site J w)) + ∑ w, extra w from sum_add_distrib,
      hc, extra_sum h J extra rfl (fun _ => rfl), Nat.add_assoc]
  have degree (w : Group J) : (f w).natDegree ≤ n w := by
    cases w with
    | none => exact direct_fibre_degree _ _ _
    | some i =>
      by_cases hz : h (some i.val) = 0
      · simpa [f,n,extra,base,direct_outside,hz] using
          wing_fibre_degree (fun d : Fibre site J (some i) => m d.val)
      · simpa [f,n,extra,base,direct_outside,Nat.pos_of_ne_zero hz] using
          direct_fibre_degree 1 (h (some i.val)) (fun d : Fibre site J (some i) => m d.val)
  change (∏ w, f w).coeff _ = _
  by_cases hj : Disjoint J (positiveWings h)
  · rw [if_pos hj]
    have hj' : positiveWings h \ J = positiveWings h := by
      ext i
      exact ⟨fun hi => (mem_sdiff.mp hi).1, fun hi => mem_sdiff.mpr ⟨hi, Finset.disjoint_right.mp hj hi⟩⟩
    rw [hj'] at sum_n
    have atTop (w : Group J) : (f w).coeff (n w) = Z w * g w := by
      cases w with
      | none =>
        simpa [f, n, extra, base, Z, g, direct_center h J hj] using
          direct_fibre_coeff (J.card+1) (h none) (fun d : Fibre site J none => m d.val)
      | some i =>
        by_cases hz : h (some i.val) = 0
        · simpa [f,n,extra,base,Z,g,armFactor,direct_outside,hz,← outside_sum site m J i] using
            wing_fibre_coeff (fun d : Fibre site J (some i) => m d.val)
        · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hz
          simpa [f,n,extra,base,Z,g,armFactor,direct_outside,ha,coeff_mul_X] using
            direct_fibre_coeff 1 (a+1) (fun d : Fibre site J (some i) => m d.val)
    have zprod : ∏ w, Z w = ∏ d, slot (m d) := by
      exact Fintype.prod_fiberwise (termSite site J) (fun d => slot (m d))
    have gprod : ∏ w, g w = (starBlock gradedSlot (J.card+1) (h none)).coeff 1 *
        ∏ i ∈ Jᶜ, armFactor site h m i := by
      rw [Fintype.prod_option]
      apply congrArg ((starBlock gradedSlot (J.card+1) (h none)).coeff 1 * ·)
      exact (prod_subtype (p := fun i => i ∉ J) Jᶜ (fun _ => mem_compl) (armFactor site h m)).symm
    rw [← sum_n, coeff_prod_bounds _ _ _ (fun w _ => degree w)]
    simp only [atTop, prod_mul_distrib, zprod, gprod]
  · rw [if_neg hj]
    have hpos : 0 < ((positiveWings h) ∩ J).card := by
      obtain ⟨i,hi,hp⟩ := Finset.not_disjoint_iff.mp hj
      exact card_pos.mpr ⟨i, mem_inter.mpr ⟨hp,hi⟩⟩
    have hc := card_sdiff_add_card_inter (positiveWings h) J
    apply coeff_eq_zero_of_natDegree_lt
    exact ((natDegree_prod_le ..).trans (sum_le_sum (fun w _ => degree w))).trans_lt (by omega)

/-- Top star coefficient from actual cut edges with arbitrary directly attached
leaves. All central edges to a leafy wing root must be absent at this degree.
A bare centre with no bare neighbour gives zero at the displayed degree. -/
theorem mixed_core_top (site : D → Option I) (p : L → Option I ⊕ D)
    (h : Option I → ℕ) (m : D → ℕ)
    (h₁ : ∀ a, (univ.filter fun l => p l = .inl a).card = h a)
    (h₂ : ∀ d, (univ.filter fun l => p l = .inr d).card = m d + 1) :
    (coreSum (core site) p (starBlock gradedSlot)).coeff (Fintype.card D + (positiveWings h).card + 1) =
      (∏ d, slot (m d)) * ∑ J : Finset I, if Disjoint J (positiveWings h) then
        (starBlock gradedSlot (J.card+1) (h none)).coeff 1 * ∏ i ∈ Jᶜ, armFactor site h m i else 0 := by
  rw [coreSum_groups_with_direct site p h m h₁ h₂, finset_sum_coeff, mul_sum]
  apply sum_congr rfl
  intro J _
  rw [fixed_mixed]
  split_ifs <;> simp

end
end DiameterSix.Cuts
