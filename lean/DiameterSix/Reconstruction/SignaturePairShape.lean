import DiameterSix.Reconstruction.SignaturePairMarks
import DiameterSix.Reconstruction.GeometryPosition

/-! The other nonterminal vertices of a pruned diameter-six tree are
neighbours of its true centre. At least one remains after removing it and
a single wing root. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph Graph Assembly LevelsSteiner LevelsMarkings
noncomputable section

variable {V : Type*} [Fintype V]

structure PairShape (G : SimpleGraph V) (c w : V) : Prop where
  adj : G.Adj c w
  positive : ∀ u, 0 < G.degree u
  separate : ∀ u, G.Adj c u → ¬ G.Adj w u
  atWing : ∀ u, u ≠ c → u ≠ w → G.Adj w u → G.degree u = 1
  offCentre : ∀ u, u ≠ c → u ≠ w → ¬ G.Adj c u → G.degree u = 1
  other : ∃ u, u ≠ c ∧ u ≠ w ∧ 1 < G.degree u

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem levelPairShape (s : Levels A B C) (hd : s.graph.diam = 6) (i : Wing s) :
    PairShape (prunedGraph s.graph) (coreEquiv s hd (.inl none)) (coreEquiv s hd (.inl (some i))) := by
  let e := coreEquiv s hd
  have adj (a b : Site s) : (prunedGraph s.graph).Adj (e (.inl a)) (e (.inl b)) ↔
      a = none ∧ b ≠ none ∨ b = none ∧ a ≠ none := (coreIso s hd).map_adj_iff
  have term (o : Site s) (k : Cluster s) :
      (prunedGraph s.graph).Adj (e (.inl o)) (e (.inr k)) ↔ o = site s k :=
    (coreIso s hd).map_adj_iff
  refine ⟨(adj none (some i)).mpr (.inl ⟨rfl,by simp⟩),?_,?_,?_,?_,?_⟩
  · intro u
    obtain ⟨o | k,rfl⟩ := e.surjective u
    · rw [prunedDegree]
      exact zero_lt_one.trans (coreDegree_pivot s hd o)
    · rw [prunedDegree,coreDegree_cluster]
      decide
  · intro u hc hw
    obtain ⟨o | k,rfl⟩ := e.surjective u
    · cases o with
      | none => exact (prunedGraph s.graph).irrefl hc
      | some j =>
        have wa := (adj (some i) (some j)).mp hw
        simp at wa
    · have h := (term none k).mp hc
      have h' := (term (some i) k).mp hw
      exact Option.noConfusion (h.trans h'.symm)
  · intro u hc _ h
    obtain ⟨o | k,rfl⟩ := e.surjective u
    · cases o with
      | none => exact (hc rfl).elim
      | some j => exact (by simpa using (adj (some i) (some j)).mp h : False).elim
    · exact (prunedDegree s hd _).trans (coreDegree_cluster s k)
  · intro u hc _ h
    obtain ⟨o | k,rfl⟩ := e.surjective u
    · cases o with
      | none => exact (hc rfl).elim
      | some j => exact (h ((adj _ _).mpr (.inl ⟨rfl,by simp⟩))).elim
    · exact (prunedDegree s hd _).trans (coreDegree_cluster s k)
  · have card : 1 < (univ : Finset (Wing s)).card := by
      simpa [Wing,siteCount,DeepWing] using two_deep_of_diameter_six s hd
    obtain ⟨j,_,k,_,hne⟩ := one_lt_card.mp card
    have ex : ∃ j : Wing s,j ≠ i := by
      by_cases h : j=i
      · exact ⟨k,fun e => hne (h.trans e.symm)⟩
      · exact ⟨j,h⟩
    obtain ⟨j,hj⟩ := ex
    refine ⟨e (.inl (some j)),?_,?_,?_⟩
    · intro h
      simpa using e.injective h
    · intro h
      exact hj (by simpa using e.injective h)
    · rw [prunedDegree]
      exact coreDegree_pivot s hd _

theorem levelBarePair (s : Levels A B C) (hd : s.graph.diam = 6)
    (hc : BareAt s hd none)
    (hw : (univ.filter (fun i : Wing s => BareAt s hd (some i))).card = 1) :
    ∃ i : Wing s, bareVertices (ThreeSpin.leafCount (levelParent s hd)) =
      {coreEquiv s hd (.inl none),coreEquiv s hd (.inl (some i))} := by
  obtain ⟨i,hi⟩ := card_eq_one.mp hw
  have test (j : Wing s) : BareAt s hd (some j) ↔ j=i := by
    have h := Finset.ext_iff.mp hi j
    simpa using h
  refine ⟨i,?_⟩
  ext u
  obtain ⟨o | k,rfl⟩ := (coreEquiv s hd).surjective u
  · cases o with
    | none => simpa [bareVertices] using hc
    | some j =>
      simpa only [bareVertices,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,
        Equiv.apply_eq_iff_eq,Sum.inl.injEq,Option.some.injEq,Option.some_ne_none,false_or]
        using test j
  · have hn := (cluster_leafCount_pos s hd k).ne'
    simp only [bareVertices,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,
      Equiv.apply_eq_iff_eq,Sum.inr_ne_inl,false_or]
    exact iff_false_intro hn

theorem pair_disjoint (G : SimpleGraph V) {c w : V} (h : PairShape G c w)
    (a b : V) : Disjoint (pairNeighbours G a b c) (pairNeighbours G a b w) := by
  apply disjoint_left.mpr
  intro i hc hw
  exact h.separate i.val (mem_filter.mp hc).2 (mem_filter.mp hw).2

def outsideDeviation (G : SimpleGraph V) (a b : V) : ℚ :=
  ∑ i : OutsidePair a b, ((2 : ℚ)^(G.degree i.val-1)-1)

theorem deviation_pos (G : SimpleGraph V) {c w : V} (h : PairShape G c w) :
    0 < outsideDeviation G c w := by
  obtain ⟨u,uc,uw,du⟩ := h.other
  apply Finset.sum_pos'
  · intro i _
    exact sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))
  · refine ⟨⟨u,by simp [uc,uw]⟩,mem_univ _,sub_pos.mpr ?_⟩
    exact one_lt_pow₀ (by norm_num) (by dsimp;omega)

private theorem pair_neighbour_card (G : SimpleGraph V) (a b v : V)
    (ab : G.Adj a b) (hv : v=a ∨ v=b) :
    (pairNeighbours G a b v).card = G.degree v-1 := by
  have all : (univ.filter (G.Adj v)) = G.neighborFinset v := by
    ext i
    simp
  have d := congrArg Finset.card all
  rw [card_neighborFinset_eq_degree,card_as_sum,sum_split_pair a b ab.ne] at d
  unfold pairNeighbours
  rw [card_as_sum]
  rcases hv with rfl | rfl
  · simp only [G.irrefl,if_false,ab,if_true,zero_add] at d
    omega
  · simp only [G.irrefl,if_false,ab.symm,if_true,add_zero] at d
    omega

theorem weight_near_pair (G : SimpleGraph V) (a b v : V) (ab : G.Adj a b) (hv : v=a ∨ v=b)
    (n : V → ℕ) :
    (∑ i ∈ pairNeighbours G a b v, jointWeight G n 1 2 i.val) =
      ((G.degree v-1 : ℕ) : ℚ) +
      ∑ i ∈ pairNeighbours G a b v, ((2:ℚ)^(G.degree i.val-1)-1) := by
  rw [←pair_neighbour_card G a b v ab hv,sum_sub_distrib]
  simp [jointWeight]

theorem all_deviation_near (G : SimpleGraph V) (a b v : V)
    (h : ∀ i : OutsidePair a b, ¬ G.Adj v i.val → G.degree i.val=1) :
    (∑ i ∈ pairNeighbours G a b v, ((2:ℚ)^(G.degree i.val-1)-1)) = outsideDeviation G a b := by
  apply sum_subset (subset_univ _)
  intro i _ hn
  have adj : ¬ G.Adj v i.val := by simpa [pairNeighbours] using hn
  simp [h i adj]

theorem zero_deviation_near (G : SimpleGraph V) (a b v : V)
    (h : ∀ i : OutsidePair a b, G.Adj v i.val → G.degree i.val=1) :
    (∑ i ∈ pairNeighbours G a b v, ((2:ℚ)^(G.degree i.val-1)-1)) = 0 := by
  apply sum_eq_zero
  intro i hi
  simp [h i (mem_filter.mp hi).2]

end
end DiameterSix.Geometry
