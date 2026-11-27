import DiameterSix.Reconstruction.Geometry
import DiameterSix.Reconstruction.SignatureFibres

/-! The terminal part of the joint type histogram, including its multiplicities,
is shared by arbitrary diameter-six trees with equal ordinary CSFs. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph Graph Assembly LevelsSteiner LevelsMarkings CoreTypesGraph BareComparison
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

private theorem leaf_data_of_adj (s : Levels A B C) (hd : s.graph.diam = 6) (c : Cluster s)
    {v : Vertices A B C} (hv : originalLeaf s.graph v) (ha : s.graph.Adj v (clusterVertex s c)) :
    eligible s v ∧ clusterKey s v = c.val := by
  induction c using clusterCases s with
  | sh b hn =>
    obtain rfl | ⟨b',hb,rfl⟩ := (adj_first s _ _).mp ha.symm
    · exact (root_not_leaf _ hd hv).elim
    · exact ⟨show s.parent₂ b' ∉ deep s from hb.symm ▸ hn,
        congrArg (fun a => some (Sum.inl a : A ⊕ B)) hb⟩
  | dp l =>
    obtain rfl | ⟨l',hl,rfl⟩ := (adj_second s _ _).mp ha.symm
    · exact ((leaf_first s _).mp hv ⟨s.parent₃ l,rfl⟩).elim
    · exact ⟨trivial,congrArg (fun b => some (Sum.inr b : A ⊕ B)) hl⟩

abbrev levelParent (s : Levels A B C) (hd : s.graph.diam = 6) :=
  originalParent s.graph (levels_is_tree s).isConnected (card_gt_two s hd)

/-- A cluster fibre has the same members as the original leaves of its actual
core vertex. Direct leaves of the centre or of a deep root cannot enter this fibre. -/
def clusterLeavesEquiv (s : Levels A B C) (hd : s.graph.diam = 6) (c : Cluster s) :
    Leaf s c ≃ {l : OriginalLeaves s.graph // levelParent s hd l = coreEquiv s hd (.inr c)} where
  toFun l := by
    let hl := eligible_originalLeaf s l.property.1
    exact ⟨⟨l.val,hl⟩,Subtype.ext (hl.unique hl.exists.choose_spec (leaf_at_cluster s c l))⟩
  invFun l := by
    have ha := l.val.property.exists.choose_spec
    change s.graph.Adj l.val.val (levelParent s hd l.val).val at ha
    rw [l.property] at ha
    exact ⟨l.val.val,leaf_data_of_adj s hd c l.val.property ha⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cluster_leafCount (s : Levels A B C) (hd : s.graph.diam = 6) (c : Cluster s) :
    leafCount (levelParent s hd) (coreEquiv s hd (.inr c)) = Fintype.card (Leaf s c) := by
  rw [Fintype.card_congr (clusterLeavesEquiv s hd c),Fintype.card_subtype,leafCount]
  apply congrArg Finset.card
  ext l
  simp

/-- A row of core excess zero gives a pool digit equal to its weight minus two. -/
def terminalEntry (r : ℕ × ℕ) : Multiset ℕ := if r.1 = 0 then {r.2 - 2} else 0

theorem pool_from_joint (s : Levels A B C) (hd : s.graph.diam = 6) :
    ((jointTypes s.graph (levels_is_tree s) (card_gt_two s hd)).map terminalEntry).sum =
      centralPool s + (deepPools s).sum := by
  let row (u : CoreVertices s.graph) :=
    ((prunedGraph s.graph).degree u-1,leafCount (levelParent s hd) u+1)
  have hleft : ((jointTypes s.graph (levels_is_tree s) (card_gt_two s hd)).map terminalEntry).sum =
      ∑ u : CoreVertices s.graph, terminalEntry (row u) := by
    simp only [jointTypes,degreeLeaves,Finset.sum,Multiset.map_map,Function.comp_def,row,levelParent]
  rw [hleft, ← (coreEquiv s hd).sum_comp (fun u => terminalEntry (row u)),Fintype.sum_sum_type]
  have hi (o : Site s) : terminalEntry (row (coreEquiv s hd (.inl o))) = 0 := by
    have hp := coreDegree_pivot s hd o
    simp [terminalEntry,row,prunedDegree,show (Cuts.core (site s)).degree (.inl o) - 1 ≠ 0 by omega]
  have hj (c : Cluster s) : terminalEntry (row (coreEquiv s hd (.inr c))) =
      {Fintype.card (Leaf s c) - 1} := by
    simp [terminalEntry,row,prunedDegree,coreDegree_cluster,cluster_leafCount]
  simp_rw [hi,hj]
  rw [sum_const_zero,zero_add,totalPool_eq_clusters]
  simpa only [Finset.sum,Multiset.map_map,Function.comp_def] using
    Multiset.sum_map_singleton (univ.val.map (fun c : Cluster s => Fintype.card (Leaf s c) - 1))

/-- Compare the ordinary input tables before any information about bare or
leafy positions is supplied on either side. -/
theorem totalPool_of_ordinaryCSFEq {A' B' C' : Type*} [Fintype A'] [Fintype B'] [Fintype C']
    (s : Levels A B C) (t : Levels A' B' C') (hd : s.graph.diam = 6)
    (hx : OrdinaryCSFEq s.graph t.graph) :
    centralPool s + (deepPools s).sum = centralPool t + (deepPools t).sum := by
  have he := (diam_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree t) hx).symm.trans hd
  have eq := jointTypes_of_ordinaryCSFEq s.graph t.graph (levels_is_tree s) (levels_is_tree t)
    (card_gt_two s hd) (card_gt_two t he) hx
  rw [←pool_from_joint s hd, ←pool_from_joint t he, eq]

end
end DiameterSix.Geometry
