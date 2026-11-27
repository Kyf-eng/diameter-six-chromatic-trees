import DiameterSix.Reconstruction.Cuts
import DiameterSix.Reconstruction.GroupedCoefficient

namespace DiameterSix
open Classical Finset SimpleGraph Graph CoreStarCuts StarBlocks
noncomputable section
variable {D L : Type*} [Fintype D] [Fintype L]

/-- The polynomial computed on the labelled bare-hub skeleton, with the
parent of every restored original leaf given by its actual cluster. -/
theorem model_top {b : ℕ} (site : D → Option (Fin b)) (q : L → D) (m : D → ℕ)
    (hm : ∀ d, (univ.filter fun l => q l = d).card = m d + 1) :
    (coreSum (Cuts.core site) (fun l => Sum.inr (q l)) (starBlock gradedSlot)).coeff
      (Fintype.card D+1) = (∏ d, slot (m d)) * classifiedTop (siteFamily site m) := by
  have actual := Cuts.coreSum_groups site q m hm (starBlock gradedSlot)
  refine (congrArg (fun P : TauRing => P.coeff (Fintype.card D+1)) actual).trans ?_
  refine Eq.trans (congrArg (fun P : TauRing => P.coeff (Fintype.card D+1)) ?_) (grouped_top site m)
  apply sum_congr _ (fun J _ => ?_)
  · ext
    simp
  · apply prod_congr _ (fun w _ => ?_)
    · ext
      simp
    · unfold Cuts.fibreSum
      apply sum_congr _ (fun Q _ => ?_)
      · ext
        simp
      · apply congrArg₂ (· * ·)
        · rfl
        · apply prod_congr _ (fun _ _ => rfl)
          ext d
          simp only [mem_compl]

end
end DiameterSix
