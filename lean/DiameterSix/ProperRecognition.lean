import DiameterSix.SpinLeaves

/-! # Recognizing trees with a leaf adjacent to every non-leaf

A single-edge cut that isolates a vertex marks an edge forced into every
spanning edge cover. The desired property says exactly that these forced
edges themselves cover the graph. Both their count and the existence of
an edge cover of that size are visible in the ordinary cut partitions. -/

noncomputable section
open Classical Finset SimpleGraph
namespace DiameterSix.Graph

variable {V W : Type*}

def AllLeafy (G : SimpleGraph V) : Prop :=
  ∀ v, ¬originalLeaf G v → ∃ l, G.Adj v l ∧ originalLeaf G l

theorem originalLeaf_iff_iso {G : SimpleGraph V} {H : SimpleGraph W} (i : G ≃g H) (v : V) :
    originalLeaf G v ↔ originalLeaf H (i v) := by
  constructor
  · rintro ⟨u,hu,unique⟩
    refine ⟨i u,i.map_adj_iff.mpr hu,fun w hw => ?_⟩
    have ha : G.Adj v (i.symm w) := i.map_adj_iff.mp (by simpa using hw)
    simpa using congrArg i (unique (i.symm w) ha)
  · rintro ⟨u,hu,unique⟩
    refine ⟨i.symm u,i.map_adj_iff.mp (by simpa using hu),fun w hw => ?_⟩
    apply i.injective
    simpa using unique (i w) (i.map_adj_iff.mpr hw)

private theorem allLeafy_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (i : G ≃g H) (h : AllLeafy G) :
    AllLeafy H := by
  intro w hw
  obtain ⟨v,ha,hl⟩ := h (i.symm w) ((originalLeaf_iff_iso i (i.symm w)).not.mpr (by simpa using hw))
  exact ⟨i v,by simpa using i.map_adj_iff.mpr ha, (originalLeaf_iff_iso i v).mp hl⟩

theorem allLeafy_iff_iso {G : SimpleGraph V} {H : SimpleGraph W} (i : G ≃g H) :
    AllLeafy G ↔ AllLeafy H := ⟨allLeafy_of_iso i,allLeafy_of_iso i.symm⟩

private theorem stays_at_isolated (H : SimpleGraph V) {v w : V} (hi : ∀ u, ¬ H.Adj v u)
    (h : H.Reachable v w) : v = w := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons ha _ => exact False.elim (hi _ ha)

variable [Fintype V]

/-- Singleton parts correspond exactly to isolated vertices of the actual
spanning graph, even when several components have order one. -/
theorem one_mem_componentSizes_iff (H : SimpleGraph V) :
    1 ∈ componentSizes H ↔ ∃ v, ∀ w, ¬ H.Adj v w := by
  classical
  change 1 ∈ (univ.image H.connectedComponentMk).val.map
    (fun c => (univ.filter fun u => H.connectedComponentMk u = c).card) ↔ _
  constructor
  · intro hh
    obtain ⟨c,hc,hp⟩ := Multiset.mem_map.mp hh
    obtain ⟨v,_,rfl⟩ := mem_image.mp hc
    obtain ⟨u,hu⟩ := card_eq_one.mp hp
    have eqU (w : V) (hw : H.Reachable w v) : w = u := by
      apply mem_singleton.mp
      rw [←hu]
      exact mem_filter.mpr ⟨mem_univ _, ConnectedComponent.eq.mpr hw⟩
    exact ⟨v,fun w ha => ha.ne ((eqU v (.refl _)).trans (eqU w ha.symm.reachable).symm)⟩
  · rintro ⟨v,hv⟩
    refine Multiset.mem_map.mpr ⟨H.connectedComponentMk v,mem_image_of_mem _ (mem_univ v),?_⟩
    have he : univ.filter (fun w => H.connectedComponentMk w = H.connectedComponentMk v) = {v} := by
      ext w
      simp only [mem_filter,mem_univ,true_and,mem_singleton,ConnectedComponent.eq]
      exact ⟨fun h => (stays_at_isolated H hv h.symm).symm, fun h => h ▸ Reachable.refl _⟩
    rw [he,card_singleton]

private theorem all_have_neighbor (G : SimpleGraph V) (hc : G.Connected) (hn : 1 < Fintype.card V)
    (v : V) : ∃ w, G.Adj v w := by
  by_contra! h
  obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card hn v
  exact hw (stays_at_isolated G h (hc v w)).symm

variable (G : SimpleGraph V) [Fintype G.edgeSet]

/-- Exactly those edges whose individual deletion produces a singleton. -/
def forcedEdges : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => 1 ∈ componentSizes (G.deleteEdges {e}))

private theorem forced_subset : forcedEdges G ⊆ G.edgeFinset := filter_subset _ _

theorem forced_card_eq_single_cut_count :
    (forcedEdges G).card = ((cutPartitions G 1).filter (fun p => 1 ∈ p)).card := by
  classical
  simp only [forcedEdges,cutPartitions,powersetCard_one,map_val,Multiset.filter_map,
    Multiset.card_map,Multiset.map_map,Function.comp_apply,Finset.card_def,filter_val]
  congr!
  ext e; simp

omit [Fintype G.edgeSet] in
private theorem leaf_forces {v w : V} (hv : originalLeaf G v) (hw : G.Adj v w) :
    1 ∈ componentSizes (G.deleteEdges {s(v,w)}) := by
  apply (one_mem_componentSizes_iff _).mpr
  refine ⟨v,fun u h => ?_⟩
  obtain ⟨ha,hn⟩ := deleteEdges_adj.mp h
  obtain rfl := hv.unique ha hw
  exact hn (Set.mem_singleton _)

private theorem forced_pair (hc : G.Connected) (hn : 1 < Fintype.card V) {v w : V} (ha : G.Adj v w) :
    s(v,w) ∈ forcedEdges G ↔ originalLeaf G v ∨ originalLeaf G w := by
  classical
  constructor
  · intro he
    obtain ⟨z,hz⟩ := (one_mem_componentSizes_iff _).mp (mem_filter.mp he).2
    obtain ⟨b,hb⟩ := all_have_neighbor G hc hn z
    have only (u : V) (hu : G.Adj z u) : s(z,u) = s(v,w) := by
      by_contra h
      exact hz u (deleteEdges_adj.mpr ⟨hu,by simpa using h⟩)
    have leaf : originalLeaf G z := ⟨b,hb,fun t ht => by
      rcases Sym2.eq_iff.mp ((only t ht).trans (only b hb).symm) with ⟨_,h⟩ | ⟨h₁,h₂⟩
      exacts [h, h₂.trans h₁]⟩
    rcases Sym2.eq_iff.mp (only b hb) with ⟨rfl,_⟩ | ⟨rfl,_⟩
    exacts [Or.inl leaf,Or.inr leaf]
  · rintro (hv | hw)
    · exact mem_filter.mpr ⟨mem_edgeFinset.mpr ha,leaf_forces G hv ha⟩
    · rw [Sym2.eq_swap]
      exact mem_filter.mpr ⟨mem_edgeFinset.mpr ha.symm,leaf_forces G hw ha.symm⟩

private theorem allLeafy_iff_forced_cover (hc : G.Connected) (hn : 1 < Fintype.card V) :
    AllLeafy G ↔ ∀ v, ∃ w, s(v,w) ∈ forcedEdges G := by
  constructor
  · intro h v
    by_cases hv : originalLeaf G v
    · obtain ⟨w,hw⟩ := hv.exists
      exact ⟨w,(forced_pair G hc hn hw).mpr (Or.inl hv)⟩
    · obtain ⟨l,ha,hl⟩ := h v hv
      exact ⟨l,(forced_pair G hc hn ha).mpr (Or.inr hl)⟩
  · intro h v hv
    obtain ⟨w,hw⟩ := h v
    have ha : G.Adj v w := mem_edgeFinset.mp (forced_subset G hw)
    exact ⟨w,ha,((forced_pair G hc hn ha).mp hw).resolve_left hv⟩

/-- For a connected graph of order at least three the compulsory edges
are in bijection with the original leaves. -/
theorem originalLeaf_card_eq_forced (hc : G.Connected) (hn : 2 < Fintype.card V) :
    Fintype.card (OriginalLeaves G) = (forcedEdges G).card := by
  classical
  let p := originalParent G hc hn
  have adj (l : OriginalLeaves G) : G.Adj l.val (p l).val := l.property.exists.choose_spec
  let f := fun l : OriginalLeaves G => s(l.val,(p l).val)
  change (univ : Finset (OriginalLeaves G)).card = _
  apply card_bij (fun l _ => f l)
  · intro l _
    exact (forced_pair G hc (by omega) (adj l)).mpr (Or.inl l.property)
  · intro l _ m _ he
    rcases Sym2.eq_iff.mp he with ⟨h,_⟩ | ⟨h,_⟩
    · exact Subtype.ext h
    · exact False.elim ((p m).property (h ▸ l.property))
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have ha : G.Adj x y := mem_edgeFinset.mp (forced_subset G he)
      rcases (forced_pair G hc (by omega) ha).mp he with hx | hy
      · let l : OriginalLeaves G := ⟨x,hx⟩
        refine ⟨l,mem_univ _,?_⟩
        change s(x,(p l).val) = s(x,y)
        rw [hx.unique (adj l) ha]
      · let l : OriginalLeaves G := ⟨y,hy⟩
        refine ⟨l,mem_univ _,?_⟩
        change s(y,(p l).val) = s(x,y)
        rw [hy.unique (adj l) ha.symm,Sym2.eq_swap]

private theorem covered_cut (D : Finset (Sym2 V)) :
    1 ∉ componentSizes (G.deleteEdges (↑D)) ↔ ∀ v, ∃ w, s(v,w) ∈ G.edgeFinset \ D := by
  classical
  rw [one_mem_componentSizes_iff]
  push_neg
  simp only [deleteEdges_adj, Finset.mem_coe, mem_sdiff, mem_edgeFinset]
  rfl

private theorem forced_in_cover (D : Finset (Sym2 V))
    (hc : ∀ v, ∃ w, s(v,w) ∈ G.edgeFinset \ D) : forcedEdges G ⊆ G.edgeFinset \ D := by
  intro e he
  refine mem_sdiff.mpr ⟨forced_subset G he,?_⟩
  intro hed
  obtain ⟨v,hv⟩ := (one_mem_componentSizes_iff _).mp (mem_filter.mp he).2
  obtain ⟨w,hw⟩ := hc v
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hw
  apply hv w (deleteEdges_adj.mpr ⟨mem_edgeFinset.mp ha,?_⟩)
  intro eqe
  rw [Set.mem_singleton_iff] at eqe
  exact hn (eqe ▸ hed)

/-- Both coordinates are given by ordinary component partitions. -/
theorem allLeafy_iff_cut_witness (hc : G.Connected) (hn : 1 < Fintype.card V) :
    AllLeafy G ↔ ∃ p ∈ cutPartitions G (G.edgeFinset.card - (forcedEdges G).card), 1 ∉ p := by
  classical
  rw [allLeafy_iff_forced_cover G hc hn]
  constructor
  · intro h
    let D := G.edgeFinset \ forcedEdges G
    have hm : D ∈ G.edgeFinset.powersetCard (G.edgeFinset.card - (forcedEdges G).card) :=
      mem_powersetCard.mpr ⟨sdiff_subset,card_sdiff (forced_subset G)⟩
    refine ⟨componentSizes (G.deleteEdges (↑D)),Multiset.mem_map.mpr ⟨D,hm,rfl⟩,(covered_cut G D).mpr ?_⟩
    rwa [show G.edgeFinset \ D = forcedEdges G from Finset.sdiff_sdiff_eq_self (forced_subset G)]
  · rintro ⟨p,hp,hs⟩
    obtain ⟨D,hd,rfl⟩ := Multiset.mem_map.mp hp
    obtain ⟨sub,eqcard⟩ := mem_powersetCard.mp hd
    have cover := (covered_cut G D).mp hs
    have he : forcedEdges G = G.edgeFinset \ D := by
      apply eq_of_subset_of_card_le (forced_in_cover G D cover)
      rw [card_sdiff sub,eqcard]
      have := card_le_card (forced_subset G)
      omega
    rwa [he]

variable {H : SimpleGraph W} [Fintype W] [Fintype H.edgeSet]

/-- The common order and the one-cut row determine the numbers of original
leaves and of vertices in the induced pruned cores. -/
theorem leaf_and_core_cards_of_ordinaryCSFEq (hG : G.IsTree) (hH : H.IsTree)
    (hn : 2 < Fintype.card V) (he : OrdinaryCSFEq G H) :
    Fintype.card (OriginalLeaves G) = Fintype.card (OriginalLeaves H) ∧
      Fintype.card (CoreVertices G) = Fintype.card (CoreVertices H) := by
  have coord := signedPowerCoeff_eq_of_ordinaryCSFEq hG hH he
  have order := order_eq_of_signedPowerCoeff_eq coord
  have row := cutPartitions_eq_of_signedPowerCoeff_eq hG hH coord 1
  have leaves : Fintype.card (OriginalLeaves G) = Fintype.card (OriginalLeaves H) := by
    rw [originalLeaf_card_eq_forced G hG.isConnected hn, originalLeaf_card_eq_forced H hH.isConnected (by omega),
      forced_card_eq_single_cut_count, forced_card_eq_single_cut_count,row]
  refine ⟨leaves,?_⟩
  have sumG := Fintype.card_congr (Equiv.sumCompl (originalLeaf G))
  have sumH := Fintype.card_congr (Equiv.sumCompl (originalLeaf H))
  rw [Fintype.card_sum] at sumG sumH
  change Fintype.card (OriginalLeaves G) + Fintype.card (CoreVertices G) = _ at sumG
  change Fintype.card (OriginalLeaves H) + Fintype.card (CoreVertices H) = _ at sumH
  omega

/-- Recognition against arbitrary comparison trees, using their ordinary
proper-coloring CSFs. Both trees have the property or neither has it. -/
theorem allLeafy_iff_of_ordinaryCSFEq (hG : G.IsTree) (hH : H.IsTree)
    (hn : 2 < Fintype.card V) (he : OrdinaryCSFEq G H) : AllLeafy G ↔ AllLeafy H := by
  have coord := signedPowerCoeff_eq_of_ordinaryCSFEq hG hH he
  have order := order_eq_of_signedPowerCoeff_eq coord
  have rows := cutPartitions_eq_of_signedPowerCoeff_eq hG hH coord
  have nH : 1 < Fintype.card W := by omega
  have ecard : G.edgeFinset.card = H.edgeFinset.card := by
    have := hG.card_edgeFinset
    have := hH.card_edgeFinset
    omega
  have forced : (forcedEdges G).card = (forcedEdges H).card := by
    rw [forced_card_eq_single_cut_count,forced_card_eq_single_cut_count,rows 1]
  rw [allLeafy_iff_cut_witness G hG.isConnected (by omega),allLeafy_iff_cut_witness H hH.isConnected nH,
    ecard,forced,rows]

/-- Diameter six already ensures that the input has at least seven vertices. -/
theorem allLeafy_iff_of_diameterSix (hG : G.IsTree) (hH : H.IsTree)
    (hd : G.diam = 6) (he : OrdinaryCSFEq G H) : AllLeafy G ↔ AllLeafy H := by
  letI := hG.isConnected.nonempty
  obtain ⟨v,w,hvw⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp,hpdist⟩ := hG.isConnected.exists_path_of_dist v w
  have hsize := hp.length_lt
  apply allLeafy_iff_of_ordinaryCSFEq G hG hH _ he
  omega

end DiameterSix.Graph
