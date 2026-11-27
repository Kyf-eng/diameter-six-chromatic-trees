import DiameterSix.CoreStarCuts
import DiameterSix.CoreStarDegree

/-! Grade the actual pruned-forest polynomial by giving every nonsingleton
star variable degree one. On the zero-singleton slice each forest
contributes zero or a monomial with coefficient one. -/

namespace DiameterSix.StarGrade
open Classical Finset Polynomial SimpleGraph CoreStarCuts CoreStarDegree
open scoped Polynomial
noncomputable section
variable {V L : Type*} [Fintype V] [Fintype L]

def graded (u : ℚ) (w : ℕ → ℚ) (j : ℕ) : ℚ[X] := if 2 ≤ j then C (w j)*X else C u
def leafCount (p : L → V) (v : V) : ℕ := (univ.filter fun l => p l = v).card
private def leafTotal (H : SimpleGraph V) (p : L → V) (c : H.ConnectedComponent) : ℕ :=
  (univ.filter fun l => H.connectedComponentMk (p l) = c).card
private def components (H : SimpleGraph V) : Finset H.ConnectedComponent := univ.image H.connectedComponentMk

private theorem mass_eq (H : SimpleGraph V) (p : L → V) (c : H.ConnectedComponent) :
    mass H (leafCount p) c = (block H c).card + leafTotal H p c := by
  simp only [mass, leafCount, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  simpa [leafTotal,block] using sum_card_fiberwise_eq_card_filter univ (block H c) p

private theorem block_degree (u : ℚ) (w : ℕ → ℚ) (k l : ℕ) :
    (starBlock (graded u w) k l).natDegree ≤ if 2 ≤ k+l then 1 else 0 := by
  unfold starBlock
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hz : graded u w 1 = C u := by simp [graded]
  have hs : ((k-1).choose j : ℚ[X])*(-(graded u w 1))^j =
      C (((k-1).choose j : ℚ)*(-u)^j) := by simp [hz]
  rw [hs]
  apply (natDegree_C_mul_le _ _).trans
  by_cases h : 2 ≤ k+l-j
  · simp only [graded,h,if_true,show 2 ≤ k+l by omega]
    exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
  · simp [graded,h]

private theorem graded_blocks (H : SimpleGraph V) (p : L → V) (u : ℚ) (w : ℕ → ℚ) :
    (blocks H p (starBlock (graded u w))).natDegree ≤
      ((components H).filter (fun c => 2 ≤ mass H (leafCount p) c)).card := by
  change (∏ c ∈ components H, starBlock (graded u w) (block H c).card (leafTotal H p c)).natDegree ≤ _
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ c ∈ components H, (if 2 ≤ mass H (leafCount p) c then 1 else 0) := by
      apply sum_le_sum
      intro c _
      rw [mass_eq]
      exact block_degree _ _ _ _
    _ = _ := by simp [sum_boole]

/-- Upper bound for arbitrary values of the independent star slots. A
bound on the heavy components is needed for each genuine retained graph. -/
theorem graded_upper (T : SimpleGraph V) (p : L → V) (u : ℚ) (w : ℕ → ℚ) (m : ℕ)
    (bound : ∀ H : SimpleGraph V, H ≤ T → ∀ S : Finset H.ConnectedComponent,
      (∀ c ∈ S, 2 ≤ mass H (leafCount p) c) → S.card ≤ m) :
    (coreSum T p (starBlock (graded u w))).natDegree ≤ m := by
  unfold coreSum
  apply natDegree_sum_le_of_forall_le
  intro F hf
  let H := fromEdgeSet (F : Set (Sym2 V))
  apply (graded_blocks H p u w).trans
  apply bound H
  · intro a b hab
    exact mem_edgeFinset.mp ((mem_powerset.mp hf) hab.1)
  · exact fun _ hc => (mem_filter.mp hc).2

private theorem zero_slot (k l : ℕ) (hk : 0 < k) :
    starBlock (graded 0 (fun _ => 1)) k l = if 2 ≤ k+l then X else 0 := by
  unfold starBlock
  rw [sum_eq_single 0]
  · simp [graded]
  · intro j _ hj
    simp [graded, zero_pow hj]
  · simp [hk]

private theorem zero_blocks (H : SimpleGraph V) (p : L → V) :
    blocks H p (starBlock (graded 0 (fun _ => 1))) =
      if ∀ c ∈ components H, 2 ≤ mass H (leafCount p) c then X^(components H).card else 0 := by
  classical
  change (∏ c ∈ components H, starBlock _ (block H c).card (leafTotal H p c)) = _
  have term (c) (hc : c ∈ components H) : starBlock (graded 0 (fun _ => 1)) (block H c).card
      (leafTotal H p c) = if 2 ≤ mass H (leafCount p) c then X else 0 := by
    obtain ⟨a,_,ha⟩ := mem_image.mp hc
    rw [zero_slot, mass_eq]
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  rw [prod_congr rfl term]
  split_ifs with h
  · exact (prod_congr rfl (fun c hc => if_pos (h c hc))).trans (by simp)
  · push_neg at h
    obtain ⟨c,hc,hm⟩ := h
    exact prod_eq_zero hc (if_neg (by omega))

/-- A genuine retained forest with m heavy components and no light ones
certifies a strictly positive coefficient on the zero-singleton slice. -/
theorem zero_slice_attained (T : SimpleGraph V) (p : L → V) (H : SimpleGraph V)
    (sub : H ≤ T) (S : Finset H.ConnectedComponent) (all : ∀ c, c ∈ S)
    (heavy : ∀ c ∈ S, 2 ≤ mass H (leafCount p) c) :
    0 < (coreSum T p (starBlock (graded 0 (fun _ => 1)))).coeff S.card := by
  classical
  have covers : components H = S := by
    ext c
    obtain ⟨v,rfl⟩ := c.exists_rep
    simp only [all,iff_true]
    exact mem_image.mpr ⟨v,mem_univ _,rfl⟩
  rw [coreSum, finset_sum_coeff]
  apply Finset.sum_pos'
  · intro F _
    rw [zero_blocks]
    split_ifs
    · simp only [coeff_X_pow]
      split <;> norm_num
    · simp
  · refine ⟨H.edgeFinset,mem_powerset.mpr (edgeFinset_mono sub),?_⟩
    rw [coe_edgeFinset, fromEdgeSet_edgeSet,zero_blocks,covers,if_pos heavy]
    simp

/-- The largest occupied nonsingleton degree is exactly the positive
vertex count. Arbitrary slot evaluations give the upper bound and the
all-ones nonsingleton specialization witnesses a nonzero coefficient. -/
theorem no_bare_edge_degree (T : SimpleGraph V) (p : L → V)
    (neighbour : ∀ u, leafCount p u = 0 → ∃ v, T.Adj u v)
    (none : ∀ u v, T.Adj u v → leafCount p u = 0 → leafCount p v ≠ 0) :
    (∀ u w, (coreSum T p (starBlock (graded u w))).natDegree ≤ (marked (leafCount p)).card) ∧
      0 < (coreSum T p (starBlock (graded 0 (fun _ => 1)))).coeff (marked (leafCount p)).card := by
  refine ⟨fun u w => graded_upper T p u w _ (fun _ hh S hs => (no_bare_edge hh _ none S hs).1), ?_⟩
  obtain ⟨H,hh,S,hcard,all,heavy⟩ := attain_no_bare_edge T _ neighbour none
  rw [← hcard]
  exact zero_slice_attained T p H hh S all heavy

/-- For a bare centre with at least one bare neighbour the largest
occupied degree is one higher. The hypotheses describe adjacency in the
core and suffice for both the bound and the positive witness. -/
theorem bare_edge_degree (T : SimpleGraph V) (p : L → V) (z v : V)
    (edge : T.Adj v z) (hz : leafCount p z = 0) (hv : leafCount p v = 0)
    (meet : ∀ u w, T.Adj u w → leafCount p u = 0 → leafCount p w = 0 → u = z ∨ w = z)
    (other : ∀ u, leafCount p u = 0 → u ≠ z → u ≠ v → ∃ a, T.Adj u a ∧ 0 < leafCount p a) :
    (∀ u w, (coreSum T p (starBlock (graded u w))).natDegree ≤ (marked (leafCount p)).card+1) ∧
      0 < (coreSum T p (starBlock (graded 0 (fun _ => 1)))).coeff ((marked (leafCount p)).card+1) := by
  refine ⟨fun u w => graded_upper T p u w _ (fun _ hh S hs =>
    (all_bare_edges_at_centre hh z _ meet S hs).1), ?_⟩
  obtain ⟨H,hh,S,hcard,all,heavy⟩ := attain_with_bare_edge T _ z v edge hz hv other
  rw [← hcard]
  exact zero_slice_attained T p H hh S all heavy

end
end DiameterSix.StarGrade
