import DiameterSix.Reconstruction.BareReconstruction

/-! The highest nonsingleton-star coefficient on an actual bare-hub tree
survives summation over all cuts. Its index is the exact polynomial degree. -/

namespace DiameterSix
open Classical Finset SimpleGraph Graph Assembly LevelsMarkings LevelsSteiner
open BareComparison StarBlocks CoreStarCuts Polynomial
noncomputable section

theorem classifiedTop_ne_zero {b : ℕ} (h : 0 < b) (F : Fin b → Multiset ℕ) :
    classifiedTop F ≠ 0 := by
  intro hz
  rw [classifiedTop_eq] at hz
  have zero : StarLayer.newtonForm (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) (fun _ => 0) b = 0 := by
    simp [StarLayer.newtonForm]
  have eq := StarLayer.newton_coefficients_unique b MvPolynomial.X _ _ (hz.trans zero.symm)
    (b-1) (by omega)
  change BareWings.starMoment F (b-1-(b-1)) = 0 at eq
  rw [Nat.sub_self,BareWings.starMoment,MvPolynomial.esymm_zero,map_one] at eq
  exact one_ne_zero eq

variable {V : Type*} [Fintype V]

/-- The measured coefficient at the number of terminal occurrences plus one
is nonzero on any bare-hub tree of diameter six. -/
theorem pruned_top_at_centre_ne_zero (G : SimpleGraph V) (g : G.IsTree)
    (d : G.diam = 6) (hg : BareHubs G) :
    (coreSum (prunedGraph G) (originalParent G g.isConnected (card_gt_two_of_diameterSix G g d))
      (starBlock gradedSlot)).coeff ((allClusters (centreLevels G g d)).card+1) ≠ 0 := by
  rw [pruned_top_at_centre G g d hg]
  apply mul_ne_zero (common_slot_product_ne_zero _)
  apply classifiedTop_ne_zero
  let s := centreLevels G g d
  have h : 1 < siteCount s := by
    simpa [s,siteCount,DeepWing] using two_deep_of_diameter_six s (levels_diameter G g d)
  exact zero_lt_one.trans h

private theorem model_degree_le {I D L : Type*} [Fintype I] [Fintype D] [Fintype L]
    (site : D → Option I) (q : L → D) (m : D → ℕ)
    (hm : ∀ d, (univ.filter (fun l => q l = d)).card = m d + 1) :
    (coreSum (Cuts.core site) (fun l => Sum.inr (q l)) (starBlock gradedSlot)).natDegree ≤
      Fintype.card D+1 := by
  rw [Cuts.coreSum_groups site q m hm]
  apply natDegree_sum_le_of_forall_le
  intro J _
  let bound := fun w : Cuts.Group J => Fintype.card (Cuts.Fibre site J w) + if w=none then 1 else 0
  have total : ∑ w, bound w = Fintype.card D+1 := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (Cuts.termSite site J))
    rw [Fintype.card_sigma] at h
    simp [bound,sum_add_distrib,h]
  rw [←total]
  apply (natDegree_prod_le ..).trans
  apply sum_le_sum
  intro w _
  cases w with
  | none => simpa [bound,Cuts.base] using central_fibre_degree (fun d : Cuts.Fibre site J none => m d.val) J.card
  | some i => simpa [bound,Cuts.base] using wing_fibre_degree (fun d : Cuts.Fibre site J (some i) => m d.val)

private theorem level_model_degree {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (s : Levels A B C) :
    (coreSum (Cuts.core (site s)) (Geometry.markedParent s) (starBlock gradedSlot)).natDegree ≤
      (allClusters s).card+1 := by
  have hc : (allClusters s).card = Fintype.card (Cluster s) := by
    simp only [allClusters,Multiset.card_map,← Finset.card_def,card_univ]
  rw [hc]
  apply model_degree_le (site s) (fun l : Geometry.L s => l.1) (fun c => Fintype.card (Leaf s c)-1)
  intro c
  have hn : 0 < Fintype.card (Leaf s c) := by
    obtain ⟨v,h,he⟩ := c.property
    exact Fintype.card_pos_iff.mpr ⟨⟨v,h,he⟩⟩
  rw [card_filter,Fintype.sum_sigma,sum_eq_single c]
  · simp
    omega
  · intro a _ ne
    simp [ne]
  · simp

private theorem pruned_degree_le_on_levels {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (G : SimpleGraph V) (g : G.IsTree) (ng : 2 < Fintype.card V) (s : Levels A B C)
    (hd : s.graph.diam = 6) (hb : BareLevels s) (e : s.graph ≃g G) :
    (coreSum (prunedGraph G) (originalParent G g.isConnected ng) (starBlock gradedSlot)).natDegree ≤
      (allClusters s).card+1 := by
  rw [pruned_eq_model G g ng (Cuts.core (site s)) (Geometry.markedParent s)
    ((Geometry.bareModelIso s hd hb).trans e) gradedSlot]
  exact level_model_degree s

/-- The τ-degree equals the number of actual terminal cluster occurrences
plus one, even when distinct occurrences have equal orders. -/
theorem pruned_natDegree_at_centre (G : SimpleGraph V) (g : G.IsTree)
    (d : G.diam = 6) (hg : BareHubs G) :
    (coreSum (prunedGraph G) (originalParent G g.isConnected (card_gt_two_of_diameterSix G g d))
      (starBlock gradedSlot)).natDegree = (allClusters (centreLevels G g d)).card+1 := by
  exact le_antisymm (pruned_degree_le_on_levels G g (card_gt_two_of_diameterSix G g d) _
    (levels_diameter G g d) ((bareHubs_iff_levels G g d).mp hg) (levelsIso G g d))
    (le_natDegree_of_ne_zero (pruned_top_at_centre_ne_zero G g d hg))

end
end DiameterSix
