import DiameterSix.Reconstruction.StarFactors
import DiameterSix.Reconstruction.CutsModel

/-! A retained terminal edge is indexed by its actual endpoint. This computes the
coefficients before any two terminals of the same order are identified. -/

namespace DiameterSix
open Classical Finset Polynomial StarBlocks CoreStarCuts Cuts
open scoped Polynomial BigOperators
noncomputable section

variable {D : Type*} [Fintype D]

abbrev cutTerm (m : D → ℕ) (k : ℕ) (Q : Finset D) : TauRing :=
  starBlock gradedSlot (k+Q.card) (∑ d ∈ Q, (m d+1)) *
    ∏ d ∈ Qᶜ, starBlock gradedSlot 1 (m d+1)

private theorem term_monomial (m : D → ℕ) (k : ℕ) (Q : Finset D) :
    cutTerm m k Q =
      C (∏ d ∈ Qᶜ, slot (m d)) * starBlock gradedSlot (k+Q.card) (∑ d ∈ Q, (m d+1)) *
        X^(Qᶜ.card) := by
  simp only [cutTerm, starBlock_terminal, prod_mul_distrib, prod_const, ← map_prod]
  ring

theorem term_bound (m : D → ℕ) (k : ℕ) (Q : Finset D) :
    (cutTerm m k Q).natDegree ≤ 1+Qᶜ.card := by
  rw [term_monomial]
  exact (natDegree_mul_le.trans (Nat.add_le_add
    ((natDegree_C_mul_le _ _).trans (starBlock_degree _ _)) (natDegree_X_pow_le _)))

theorem term_coeff (m : D → ℕ) (k r : ℕ) (Q : Finset D) :
    (cutTerm m k Q).coeff (r + Qᶜ.card) =
      (∏ d ∈ Qᶜ, slot (m d)) *
        (starBlock gradedSlot (k+Q.card) (∑ d ∈ Q, (m d+1))).coeff r := by
  rw [term_monomial, coeff_mul_X_pow, coeff_C_mul]

/-- A terminal edge retained in the central component lowers its possible
degree below the central target. -/
theorem central_cut_lower (m : D → ℕ) (k : ℕ) {Q : Finset D} (hn : Q.Nonempty) :
    (cutTerm m k Q).natDegree ≤ Fintype.card D := by
  have hc := Q.card_add_card_compl
  have hq := hn.card_pos
  exact (term_bound m k Q).trans (by omega)

/-- At a detached root, retaining at least two terminal edges loses a degree. -/
theorem wing_cut_lower (m : D → ℕ) {Q : Finset D} (hQ : 2 ≤ Q.card) :
    (cutTerm m 1 Q).natDegree < Fintype.card D := by
  have hc := Q.card_add_card_compl
  exact (term_bound m 1 Q).trans_lt (by omega)

theorem central_fibre_degree (m : D → ℕ) (k : ℕ) :
    (fibreSum (k+1) m (starBlock gradedSlot)).natDegree ≤ Fintype.card D + 1 := by
  unfold fibreSum
  apply natDegree_sum_le_of_forall_le
  intro Q _
  exact (term_bound m (k+1) Q).trans (by have := Q.card_add_card_compl; omega)

theorem central_fibre_coeff (m : D → ℕ) {s k : ℕ} (hk : k ≤ s) :
    (fibreSum (k+1) m (starBlock gradedSlot)).coeff (Fintype.card D + 1) =
      (∏ d, slot (m d)) * bareBlock s k := by
  change (∑ Q : Finset D, cutTerm m (k+1) Q).coeff _ = _
  rw [finset_sum_coeff, sum_eq_single (∅ : Finset D)]
  · simpa [add_comm, starBlock_central (s := s) hk] using term_coeff m (k+1) 1 ∅
  · intro Q _ hQ
    exact coeff_eq_zero_of_natDegree_lt ((central_cut_lower m (k+1) (nonempty_iff_ne_empty.mpr hQ)).trans_lt (Nat.lt_succ_self _))
  · simp

theorem isolated_term (m : D → ℕ) :
    cutTerm m 1 ∅ = C ((∏ d, slot (m d)) * singletonStar) * X ^ (Fintype.card D) := by
  rw [term_monomial]
  simp

theorem wing_fibre_degree (m : D → ℕ) :
    (fibreSum 1 m (starBlock gradedSlot)).natDegree ≤ Fintype.card D := by
  unfold fibreSum
  apply natDegree_sum_le_of_forall_le
  intro Q _
  by_cases hQ : Q = ∅
  · subst Q
    change (cutTerm m 1 ∅).natDegree ≤ _
    rw [isolated_term]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  · exact central_cut_lower m 1 (nonempty_iff_ne_empty.mpr hQ)

theorem wing_fibre_coeff (m : D → ℕ) :
    (fibreSum 1 m (starBlock gradedSlot)).coeff (Fintype.card D) =
      (∏ d, slot (m d)) * (singletonStar + ∑ d, rho (m d)) := by
  let n := Fintype.card D
  let Z := ∏ d, slot (m d)
  let value := fun Q : Finset D => (cutTerm m 1 Q).coeff n
  have empty : value ∅ = Z * singletonStar := by
    change (cutTerm m 1 ∅).coeff (Fintype.card D) = _
    rw [isolated_term]
    simpa only [Nat.zero_add,coeff_C_zero] using coeff_mul_X_pow (C (Z * singletonStar)) n 0
  have single (d : D) : value {d} = Z * rho (m d) := by
    have hc : n = 1 + ({d} : Finset D)ᶜ.card := by
      simpa [n] using ({d} : Finset D).card_add_card_compl.symm
    have hp : slot (m d) * (∏ a ∈ ({d} : Finset D)ᶜ, slot (m a)) = Z := by
      simpa [Z] using ({d} : Finset D).prod_mul_prod_compl (fun a => slot (m a))
    dsimp only [value]
    rw [hc, term_coeff]
    simp only [card_singleton, sum_singleton, Nat.one_add, starBlock_with_root, coeff_mul_X,
      coeff_C_zero]
    rw [← hp]
    ring
  let singles := (univ : Finset D).image (fun d => ({d} : Finset D))
  have skip : ∀ Q ∈ (univ : Finset (Finset D)), Q ∉ insert ∅ singles → value Q = 0 := by
    intro Q _ hQ
    have hn : 2 ≤ Q.card := by
      by_cases two : 2 ≤ Q.card
      · exact two
      exfalso
      rcases (show Q.card = 0 ∨ Q.card = 1 by omega) with h | h
      · exact hQ (by simp [card_eq_zero.mp h])
      · obtain ⟨d,rfl⟩ := card_eq_one.mp h
        exact hQ (mem_insert_of_mem (mem_image.mpr ⟨d, mem_univ _, rfl⟩))
    exact coeff_eq_zero_of_natDegree_lt (wing_cut_lower m hn)
  change (∑ Q : Finset D, cutTerm m 1 Q).coeff n = _
  rw [finset_sum_coeff]
  change (∑ Q, value Q) = _
  rw [← sum_subset (subset_univ (insert ∅ singles)) skip,
    sum_insert (by simp [singles]), empty, sum_image]
  · simp_rw [single]
    rw [mul_add, mul_sum]
  · exact fun _ _ _ _ h => singleton_inj.mp h

end
end DiameterSix
