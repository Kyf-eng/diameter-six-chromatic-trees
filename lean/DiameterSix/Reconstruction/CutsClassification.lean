import DiameterSix.Reconstruction.Cuts
import DiameterSix.Reconstruction.GroupedCoefficient

/-! Characterize exactly which individual retained skeletons attain the
highest star layer before summing over any cut or identifying equal orders. -/
namespace DiameterSix.Cuts
open Classical Finset Polynomial StarBlocks CoreStarCuts
open scoped Polynomial BigOperators
noncomputable section

private theorem central_nonzero (k : ℕ) : bareBlock k k ≠ 0 ↔ 0 < k := by
  cases k with
  | zero => simp [bareBlock_binomial]
  | succ n =>
    let φ := Polynomial.evalRingHom (0 : Rho)
    have hx : φ (X : StarRing) = 0 := Polynomial.eval_X
    have hn : φ (slot n) ≠ 0 := by
      rw [slot,map_prod]
      apply prod_ne_zero_iff.mpr
      intro j _
      change Polynomial.eval 0 (X + C (MvPolynomial.X j : Rho)) ≠ 0
      simp
    have h : φ (bareBlock (n+1) (n+1)) = φ (slot n) := by
      rw [bareBlock_binomial,map_sum,sum_eq_single n]
      · simp
      · intro j hj hne
        have hj' := mem_range.mp hj
        change φ (slot j * ((-(X : StarRing))^(n+1-(j+1)) * _)) = 0
        simp [hx,show n-j ≠ 0 by omega]
      · simp
    exact iff_of_true (fun hz => hn (h.symm.trans ((congrArg φ hz).trans (map_zero φ)))) (Nat.zero_lt_succ _)

variable {D : Type*} [Fintype D]

private theorem central_term_bound (m : D → ℕ) (k : ℕ) (Q : Finset D) :
    (cutTerm m k Q).natDegree ≤ Fintype.card D+1 :=
  (term_bound m k Q).trans (by have := Q.card_add_card_compl; omega)

private theorem central_term_top (m : D → ℕ) (k : ℕ) (Q : Finset D) :
    (cutTerm m (k+1) Q).coeff (Fintype.card D+1) ≠ 0 ↔ 0 < k ∧ Q = ∅ := by
  by_cases hq : Q = ∅
  · subst Q
    have h := term_coeff m (k+1) 1 ∅
    have he : (cutTerm m (k+1) ∅).coeff (Fintype.card D+1) = (∏ d, slot (m d)) * bareBlock k k := by
      simpa [add_comm,starBlock_central (s := k) le_rfl] using h
    rw [he]
    have hp : (∏ d, slot (m d)) ≠ 0 := prod_ne_zero_iff.mpr fun d _ => slot_nonzero _
    simp [hp,central_nonzero]
  · have h := central_cut_lower m (k+1) (nonempty_iff_ne_empty.mpr hq)
    simp [coeff_eq_zero_of_natDegree_lt (h.trans_lt (Nat.lt_succ_self _)),hq]

private theorem detached_term_bound (m : D → ℕ) (Q : Finset D) :
    (cutTerm m 1 Q).natDegree ≤ Fintype.card D := by
  by_cases h : Q = ∅
  · subst Q
    rw [isolated_term]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  · exact central_cut_lower m 1 (nonempty_iff_ne_empty.mpr h)

private theorem detached_term_top (m : D → ℕ) (Q : Finset D) :
    (cutTerm m 1 Q).coeff (Fintype.card D) ≠ 0 ↔ Q.card ≤ 1 := by
  by_cases htwo : 2 ≤ Q.card
  · simp [coeff_eq_zero_of_natDegree_lt (wing_cut_lower m htwo),show ¬ Q.card ≤ 1 by omega]
  · have hle : Q.card ≤ 1 := by omega
    refine iff_of_true ?_ hle
    rcases (show Q.card = 0 ∨ Q.card = 1 by omega) with h | h
    · obtain rfl := card_eq_zero.mp h
      have c := coeff_mul_X_pow (C ((∏ d, slot (m d)) * singletonStar)) (Fintype.card D) 0
      simp only [Nat.zero_add,coeff_C_zero] at c
      rw [isolated_term,c]
      exact mul_ne_zero (prod_ne_zero_iff.mpr fun d _ => slot_nonzero (m d)) Polynomial.X_ne_zero
    · obtain ⟨d,rfl⟩ := card_eq_one.mp h
      have hc : Fintype.card D = 1 + ({d} : Finset D)ᶜ.card := by
        simpa using ({d} : Finset D).card_add_card_compl.symm
      rw [hc,term_coeff]
      simp only [card_singleton,sum_singleton,Nat.one_add,starBlock_with_root,coeff_mul_X,coeff_C_zero]
      exact mul_ne_zero (prod_ne_zero_iff.mpr fun a _ => slot_nonzero (m a))
        (mul_ne_zero (slot_nonzero _) (Polynomial.C_ne_zero.mpr (MvPolynomial.X_ne_zero _)))

variable {I L : Type*} [Fintype I] [Fintype L]

/-- A concrete cut contributes in degree |D|+1 precisely when the centre
retains a wing root, its whole component retains no terminal, and each
separated wing root retains at most one terminal. All terminal occurrences
are labelled, including terminals of repeated order in the same wing. -/
theorem cut_reaches_top_iff (site : D → Option I) (J : Finset I) (S : Finset D)
    (q : L → D) (m : D → ℕ) (hm : ∀ d, (univ.filter fun l => q l = d).card = m d + 1) :
    (blocks (Forest site J S) (fun l => Sum.inr (q l)) (starBlock gradedSlot)).coeff
        (Fintype.card D+1) ≠ 0 ↔
      J.Nonempty ∧ localSet (termSite site J) S none = ∅ ∧
        ∀ i : {i : I // i ∉ J}, (localSet (termSite site J) S (some i)).card ≤ 1 := by
  let n := fun w : Group J => Fintype.card (Fibre site J w) + if w = none then 1 else 0
  let f := fun w : Group J => cutTerm (fun d : Fibre site J w => m d.val) (base J w) (localSet (termSite site J) S w)
  have he : blocks (Forest site J S) (fun l => Sum.inr (q l)) (starBlock gradedSlot) = ∏ w, f w := by
    rw [blocks_single_cut site J S q m hm (starBlock gradedSlot)]
    apply prod_congr rfl
    intro w _
    dsimp only [f,cutTerm]
    congr 1
    apply prod_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_compl]
  have ns : ∑ w, n w = Fintype.card D + 1 := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (termSite site J))
    rw [Fintype.card_sigma] at h
    simp [n,sum_add_distrib,h]
  have hb (w) : (f w).natDegree ≤ n w := by
    cases w with
    | none => simpa [f,n] using central_term_bound (fun d : Fibre site J none => m d.val) (base J none) (localSet (termSite site J) S none)
    | some i => simpa [f,n,base] using detached_term_bound (fun d : Fibre site J (some i) => m d.val) (localSet (termSite site J) S (some i))
  have hc : (f none).coeff (n none) ≠ 0 ↔ 0 < J.card ∧ localSet (termSite site J) S none = ∅ := by
    simpa [f,n,base] using central_term_top (fun d : Fibre site J none => m d.val) J.card (localSet (termSite site J) S none)
  have hw (i : {i : I // i ∉ J}) : (f (some i)).coeff (n (some i)) ≠ 0 ↔
      (localSet (termSite site J) S (some i)).card ≤ 1 := by
    simpa [f,n,base] using detached_term_top (fun d : Fibre site J (some i) => m d.val) (localSet (termSite site J) S (some i))
  rw [he,←ns,coeff_prod_bounds _ _ _ (fun w _ => hb w),prod_ne_zero_iff]
  simp only [mem_univ,true_implies]
  constructor
  · intro h
    exact ⟨card_pos.mp (hc.mp (h none)).1,(hc.mp (h none)).2,fun i => (hw i).mp (h (some i))⟩
  · rintro ⟨hJ,hQ,hW⟩ w
    cases w with
    | none => exact hc.mpr ⟨hJ.card_pos,hQ⟩
    | some i => exact (hw i).mpr (hW i)

end
end DiameterSix.Cuts
