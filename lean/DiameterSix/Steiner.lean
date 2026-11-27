import DiameterSix.Graph

/-! # Recovering Steiner subtree sizes of arbitrary marked sets

The Steiner edge set of a nonempty marked set in a tree is the union of
the unique paths between pairs of its vertices. This description also
assigns zero edges to a singleton. -/

noncomputable section
open Classical Finset SimpleGraph

namespace DiameterSix.Graph

variable {V : Type*} {G : SimpleGraph V}

private def pathEdges (hG : G.IsTree) (u v : V) : Finset (Sym2 V) :=
  (hG.existsUnique_path u v).exists.choose.edges.toFinset

/-- Pairwise path union of the marked vertices; every spanning connected
subgraph containing the marks must contain all these edges. -/
def steinerEdges (hG : G.IsTree) (A : Finset V) : Finset (Sym2 V) :=
  A.biUnion (fun u => A.biUnion (pathEdges hG u))

/-- All marked vertices lie in a single component (vacuously for the empty set). -/
def together (H : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, H.Reachable u v

theorem together_delete_iff (hG : G.IsTree) (A : Finset V) (D : Finset (Sym2 V)) :
    together (G.deleteEdges (↑D)) A ↔ Disjoint D (steinerEdges hG A) := by
  classical
  rw [Finset.disjoint_left]
  constructor
  · intro ha e he hes
    obtain ⟨u, hu, h⟩ := mem_biUnion.mp hes
    obtain ⟨v, hv, hev⟩ := mem_biUnion.mp h
    have hp := (hG.existsUnique_path u v).exists.choose_spec
    exact ((reachable_delete_iff_avoids hG _ hp D).mp (ha u hu v hv)) e
      (List.mem_toFinset.mp hev) he
  · intro h u hu v hv
    have hp := (hG.existsUnique_path u v).exists.choose_spec
    apply (reachable_delete_iff_avoids hG _ hp D).mpr
    intro e hep he
    exact h he (mem_biUnion.mpr ⟨u, hu, mem_biUnion.mpr ⟨v, hv, List.mem_toFinset.mpr hep⟩⟩)

private theorem steinerEdges_subset [Fintype G.edgeSet] (hG : G.IsTree) (A : Finset V) :
    steinerEdges hG A ⊆ G.edgeFinset := by
  classical
  intro e he
  obtain ⟨u, _, h⟩ := mem_biUnion.mp he
  obtain ⟨v, _, he'⟩ := mem_biUnion.mp h
  exact mem_edgeFinset.mpr ((hG.existsUnique_path u v).exists.choose.edges_subset_edgeSet
    (List.mem_toFinset.mp he'))

theorem count_together_cuts [Fintype G.edgeSet] (hG : G.IsTree) (A : Finset V) (k : ℕ) :
    ((G.edgeFinset.powersetCard k).filter
      (fun D : Finset (Sym2 V) => together (G.deleteEdges (↑D)) A)).card =
    (G.edgeFinset.card - (steinerEdges hG A).card).choose k := by
  classical
  have eqn : (G.edgeFinset.powersetCard k).filter
      (fun D : Finset (Sym2 V) => together (G.deleteEdges (↑D)) A) =
      (G.edgeFinset \ steinerEdges hG A).powersetCard k := by
    ext D
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hD,hk⟩,hna⟩
      have hh := Finset.disjoint_left.mp ((together_delete_iff hG A D).mp hna)
      exact ⟨fun e he => mem_sdiff.mpr ⟨hD he,hh he⟩,hk⟩
    · rintro ⟨hD,hk⟩
      refine ⟨⟨fun x hx => (mem_sdiff.mp (hD hx)).1,hk⟩,
        (together_delete_iff hG A D).mpr (Finset.disjoint_left.mpr ?_)⟩
      exact fun x hx => (mem_sdiff.mp (hD hx)).2
  rw [eqn, card_powersetCard, card_sdiff (steinerEdges_subset hG A)]

variable [Fintype V]

private theorem count_together_marks (H : SimpleGraph V) {j : ℕ} (hj : 0 < j) :
    ((univ.powersetCard j).filter (together H)).card =
    ((componentSizes H).map (fun n => n.choose j)).sum := by
  classical
  let f := H.connectedComponentMk
  let cs := univ.image f
  let B := fun c => univ.filter (fun u => f u = c)
  have eqn : (univ.powersetCard j).filter (together H) =
       cs.biUnion (fun c => (B c).powersetCard j) := by
    ext A
    constructor
    · intro ha
      obtain ⟨has, hco⟩ := mem_filter.mp ha
      obtain ⟨u,hu⟩ := card_pos.mp (by simpa only [(mem_powersetCard.mp has).2] using hj :
        0 < A.card)
      apply mem_biUnion.mpr
      refine ⟨f u,mem_image_of_mem f (mem_univ u),mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp has).2⟩⟩
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,ConnectedComponent.sound (hco v hv u hu)⟩
    · intro ha
      obtain ⟨c,_,hA⟩ := mem_biUnion.mp ha
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hA
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hcard⟩, ?_⟩
      intro u hu v hv
      exact ConnectedComponent.exact (((mem_filter.mp (hsub hu)).2).trans
        (mem_filter.mp (hsub hv)).2.symm)
  have hd : (cs : Set H.ConnectedComponent).PairwiseDisjoint
       (fun c => (B c).powersetCard j) := by
    intro c _ d _ hcd
    apply Finset.disjoint_left.mpr
    intro A hc hd
    obtain ⟨hc', hk⟩ := mem_powersetCard.mp hc
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < A.card)
    exact hcd ((mem_filter.mp (hc' hu)).2.symm.trans
      (mem_filter.mp ((mem_powersetCard.mp hd).1 hu)).2)
  rw [eqn,card_biUnion hd]
  simp only [card_powersetCard, componentSizes, sum_eq_multiset_sum, Multiset.map_map]
  rfl

/-- Every Steiner binomial moment is determined from a row of cut partitions. -/
theorem steiner_moment [Fintype G.edgeSet] (hG : G.IsTree) {j : ℕ} (hj : 0 < j) (k : ℕ) :
    ((cutPartitions G k).map (fun p => (p.map (fun n => n.choose j)).sum)).sum =
    ∑ A ∈ (univ : Finset V).powersetCard j, (G.edgeFinset.card - (steinerEdges hG A).card).choose k := by
  classical
  calc
    _ = ∑ D ∈ G.edgeFinset.powersetCard k,
          ((componentSizes (G.deleteEdges (↑D))).map (fun n => n.choose j)).sum := by
      simp only [cutPartitions, sum_eq_multiset_sum, Multiset.map_map]
      rfl
    _ = ∑ D ∈ G.edgeFinset.powersetCard k, ∑ A ∈ (univ : Finset V).powersetCard j,
          if together (G.deleteEdges (↑D)) A then 1 else 0 := by
      apply sum_congr rfl
      intro D _
      rw [← count_together_marks _ hj,card_filter]
    _ = ∑ A ∈ (univ : Finset V).powersetCard j, ∑ D ∈ G.edgeFinset.powersetCard k,
          if together (G.deleteEdges (↑D)) A then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro A _
      simpa only [card_filter] using count_together_cuts hG A k

def steinerCount (hG : G.IsTree) (j d : ℕ) : ℕ :=
  ((univ.powersetCard j).filter (fun A => (steinerEdges hG A).card = d)).card

private theorem group_steiner [Fintype G.edgeSet] (hG : G.IsTree) (j k : ℕ) :
    ∑ A ∈ (univ : Finset V).powersetCard j, (G.edgeFinset.card - (steinerEdges hG A).card).choose k =
    ∑ d ∈ range (G.edgeFinset.card + 1), steinerCount hG j d * (G.edgeFinset.card-d).choose k := by
  classical
  let f := fun A : Finset V => (steinerEdges hG A).card
  have hbound : ∀ A ∈ (univ : Finset V).powersetCard j, f A ∈ range (G.edgeFinset.card+1) :=
    fun A _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (steinerEdges_subset hG A)))
  simpa [f, steinerCount] using
    (sum_fiberwise_of_maps_to' hbound (fun d => (G.edgeFinset.card-d).choose k)).symm

private theorem steinerCount_above [Fintype G.edgeSet] (hG : G.IsTree) (j : ℕ) {d : ℕ}
    (hd : G.edgeFinset.card < d) : steinerCount hG j d = 0 := by
  classical
  apply card_eq_zero.mpr
  apply filter_false_of_mem
  intro A _
  exact (lt_of_le_of_lt (card_le_card (steinerEdges_subset hG A)) hd).ne

/-- For every nonempty mark count, equality of ordinary signed power-sum
coefficients forces equality of the whole Steiner size histogram. -/
theorem steinerCount_eq_of_signedPowerCoeff_eq {W : Type*} [Fintype W] {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (hG : G.IsTree) (hH : H.IsTree)
    (h : ∀ p, signedPowerCoeff G p = signedPowerCoeff H p) {j : ℕ} (hj : 0 < j) (d : ℕ) :
    steinerCount hG j d = steinerCount hH j d := by
  classical
  have hcuts := cutPartitions_eq_of_signedPowerCoeff_eq hG hH h
  have hn := order_eq_of_signedPowerCoeff_eq h
  have eG := hG.card_edgeFinset
  have eH := hH.card_edgeFinset
  have heq : G.edgeFinset.card = H.edgeFinset.card := by omega
  by_cases hd : d ≤ G.edgeFinset.card
  · apply choose_transform_injective G.edgeFinset.card _ _ _ d hd
    intro k
    rw [← group_steiner hG, ← steiner_moment hG hj, hcuts k,
      steiner_moment hH hj, group_steiner hH, ← heq]
  · rw [steinerCount_above hG j (by omega), steinerCount_above hH j (by omega)]

/-- The full nonempty-mark Steiner histogram in the power-sum presentation. -/
theorem steinerCount_eq_of_csfInPowerSums_eq {W : Type*} [Fintype W] {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (hG : G.IsTree) (hH : H.IsTree)
    (h : csfInPowerSums G = csfInPowerSums H) {j : ℕ} (hj : 0 < j) (d : ℕ) :
    steinerCount hG j d = steinerCount hH j d := by
  apply steinerCount_eq_of_signedPowerCoeff_eq hG hH _ hj d
  intro p
  simpa only [coeff_csfInPowerSums] using congrArg (MvPolynomial.coeff (Multiset.toFinsupp p)) h

end DiameterSix.Graph
