import DiameterSix.Reconstruction.GeometryBase

/-! The joint core degree/weight table recognizes the bare central star
against each diameter-six comparison tree. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph Graph Assembly LevelsSteiner LevelsMarkings CoreTypesGraph
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Exactly the terminal occurrences have core degree one. -/
theorem coreDegree_cluster (s : Levels A B C) (c : Cluster s) :
    (Cuts.core (site s)).degree (.inr c) = 1 := by
  rw [← card_neighborFinset_eq_degree]
  apply card_eq_one.mpr
  refine ⟨.inl (site s c),?_⟩
  ext v
  cases v <;> simp [Cuts.core,attachLeaves]

omit [Fintype A] [Fintype B] in
/-- Every wing has a terminal occurrence at its own site. -/
theorem cluster_at_wing (s : Levels A B C) (i : Wing s) :
    ∃ c : Cluster s, site s c = some i := by
  let a := wing s i
  obtain ⟨l,_,he⟩ := mem_image.mp a.property
  refine ⟨deepCluster s l,?_⟩
  rw [site_deep]
  apply congrArg some
  change wingIndex s ⟨_,parent_deep s l⟩ = i
  rw [←wingIndex_wing s i]
  exact congrArg (wingIndex s) (Subtype.ext he)

/-- The central vertex and every deep-wing root have at least two distinct
nonleaf neighbors, even when all the cluster orders happen to be equal. -/
theorem coreDegree_pivot (s : Levels A B C) (hd : s.graph.diam = 6) (o : Site s) :
    1 < (Cuts.core (site s)).degree (.inl o) := by
  rw [←card_neighborFinset_eq_degree,Finset.one_lt_card]
  cases o with
  | none =>
    have hb : 1 < Fintype.card (Wing s) := by
      simpa [Wing,siteCount,DeepWing] using two_deep_of_diameter_six s hd
    obtain ⟨i,_,j,_,hne⟩ := Finset.one_lt_card.mp
      (show 1 < (univ : Finset (Wing s)).card from by rwa [card_univ])
    exact ⟨.inl (some i), (mem_neighborFinset _ _ _).mpr (.inl ⟨rfl,by simp⟩),
      .inl (some j), (mem_neighborFinset _ _ _).mpr (.inl ⟨rfl,by simp⟩), by simpa using hne⟩
  | some i =>
    obtain ⟨c,hc⟩ := cluster_at_wing s i
    exact ⟨.inl none,(mem_neighborFinset _ _ _).mpr (.inr ⟨rfl,by simp⟩),
      .inr c,(mem_neighborFinset _ _ _).mpr hc.symm, Sum.inl_ne_inr⟩

/-- Transport computed degrees along the actual pruning isomorphism. -/
theorem prunedDegree (s : Levels A B C) (hd : s.graph.diam = 6) (u : K s) :
    (prunedGraph s.graph).degree (coreEquiv s hd u) = (Cuts.core (site s)).degree u := by
  have e := (Fintype.card_congr ((coreIso s hd).mapNeighborSet u)).symm
  simpa only [card_neighborSet_eq_degree] using e

/-- Geometric form of the bare hypothesis using adjacency in the original graph. -/
theorem bareLevels_iff_no_leaf_at_pivot (s : Levels A B C) (hd : s.graph.diam = 6) :
    BareLevels s ↔ ∀ o : Site s, ∀ v, s.graph.Adj (pivot s o) v → ¬ originalLeaf s.graph v := by
  constructor
  · rintro hb (_ | i) v hv
    · obtain ⟨a,rfl⟩ := (adj_root s v).mp hv
      exact fun h => (leaf_first s a).mp h (hb.1 a)
    · obtain rfl | ⟨b,hb',rfl⟩ := (adj_first s _ v).mp hv
      · exact root_not_leaf _ hd
      · exact fun h => (leaf_second s b).mp h (hb.2 b (hb' ▸ (wing s i).property))
  · intro h
    constructor
    · intro a
      by_contra hn
      exact h none (V₁ a) ((adj_root s _).mpr ⟨a,rfl⟩) ((leaf_first s a).mpr hn)
    · intro b hb
      by_contra hn
      let a : DeepWing s := ⟨s.parent₂ b,hb⟩
      have ha : s.graph.Adj (pivot s (some (wingIndex s a))) (V₂ b) := by
        simp only [pivot,wing_wingIndex]
        exact (adj_first s _ _).mpr (.inr ⟨b,rfl,rfl⟩)
      exact h _ (V₂ b) ha ((leaf_second s b).mpr hn)

theorem leafCount_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hg : G.Connected) (hn : 2 < Fintype.card V) (u : CoreVertices G) :
    0 < leafCount (originalParent G hg hn) u ↔ ∃ v, G.Adj u.val v ∧ originalLeaf G v := by
  simp only [leafCount,Finset.card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨l,hl⟩
    exact ⟨l.val, hl ▸ l.property.exists.choose_spec.symm, l.property⟩
  · rintro ⟨l,hl,h⟩
    refine ⟨⟨l,h⟩,Subtype.ext ?_⟩
    exact h.unique h.exists.choose_spec hl.symm

/-- Observable predicate on the unrooted joint type histogram. -/
def BareRows (J : Multiset (ℕ × ℕ)) : Prop :=
  ∀ row ∈ J, 0 < row.1 → row.2 = 1

/-- Interpreting the observable rows directly on the finite input graph. -/
theorem bareRows_iff_hubs {V : Type*} [Fintype V] (G : SimpleGraph V)
    (g : G.IsTree) (hn : 2 < Fintype.card V) :
    BareRows (jointTypes G g hn) ↔ ∀ u : CoreVertices G,
      1 < (prunedGraph G).degree u → ∀ l, G.Adj u.val l → ¬ originalLeaf G l := by
  change (∀ r ∈ ((univ : Finset (CoreVertices G)).val.map
    (fun u => ((prunedGraph G).degree u,leafCount (originalParent G g.isConnected hn) u))).map
    (fun r => (r.1-1,r.2+1)), 0<r.1 → r.2=1) ↔ _
  rw [Multiset.map_map]
  constructor
  · intro h u hu v hv hl
    have hp := (leafCount_pos G g.isConnected hn u).mpr ⟨v,hv,hl⟩
    have hz := h _ (Multiset.mem_map.mpr ⟨u,by simp,rfl⟩)
      (show 0 < (prunedGraph G).degree u - 1 by omega)
    change leafCount (originalParent G g.isConnected hn) u + 1 = 1 at hz
    omega
  · intro h r hr
    obtain ⟨u,_,rfl⟩ := Multiset.mem_map.mp hr
    change 0 < (prunedGraph G).degree u - 1 → leafCount (originalParent G g.isConnected hn) u+1 = 1
    intro hu
    have hn' : ¬ 0 < leafCount (originalParent G g.isConnected hn) u := by
      intro hp
      obtain ⟨l,ha,hl⟩ := (leafCount_pos G g.isConnected hn u).mp hp
      exact h u (by omega) l ha hl
    omega

/-- On a diameter-six three-shell tree the degree-positive rows are
precisely the centre and the deep roots. Their weights recognize bare
membership from a single unrooted table. -/
theorem bareLevels_iff_joint (s : Levels A B C) (hd : s.graph.diam = 6) :
    BareLevels s ↔ BareRows (jointTypes s.graph (levels_is_tree s) (card_gt_two s hd)) := by
  rw [bareRows_iff_hubs,bareLevels_iff_no_leaf_at_pivot s hd]
  constructor
  · intro h u hu
    obtain ⟨o|j,rfl⟩ := (coreEquiv s hd).surjective u
    · exact h o
    · rw [prunedDegree,coreDegree_cluster] at hu
      omega
  · intro h o
    apply h (coreEquiv s hd (.inl o))
    simpa only [prunedDegree] using coreDegree_pivot s hd o

theorem bareLevels_of_ordinaryCSFEq {A' B' C' : Type*} [Fintype A'] [Fintype B'] [Fintype C']
    (s : Levels A B C) (t : Levels A' B' C') (hd : s.graph.diam = 6)
    (h : OrdinaryCSFEq s.graph t.graph) (hb : BareLevels s) : BareLevels t := by
  have he := (diam_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree t) h).symm.trans hd
  have eq := jointTypes_of_ordinaryCSFEq s.graph t.graph (levels_is_tree s) (levels_is_tree t)
    (card_gt_two s hd) (card_gt_two t he) h
  exact (bareLevels_iff_joint t he).mpr (eq ▸ (bareLevels_iff_joint s hd).mp hb)

end
end DiameterSix.Geometry
