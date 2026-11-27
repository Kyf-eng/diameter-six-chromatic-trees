import DiameterSix.Assembly
import DiameterSix.RootPaths

/-!
# Extremal marks on the actual three-level tree

Edges are indexed by their child. Deep branches are identified by the image
of the two parent maps on level-three vertices. The paths, entry edges and
all residual edges below are constructed from the two parent maps.
-/

namespace DiameterSix.LevelsSteiner

open Classical Finset SimpleGraph DiameterSix.Assembly
noncomputable section

variable {A B C : Type*}
local instance (priority := 10000) : DecidableEq (Vertices A B C) := Classical.decEq _
abbrev Tag (A B C : Type*) := A ⊕ (B ⊕ C)
private abbrev root : Vertices A B C := .inl ()
private abbrev v₁ (a : A) : Vertices A B C := .inr (.inl a)
private abbrev v₂ (b : B) : Vertices A B C := .inr (.inr (.inl b))
private abbrev v₃ (c : C) : Vertices A B C := .inr (.inr (.inr c))

def childEdge (s : Levels A B C) : Tag A B C → Sym2 (Vertices A B C)
  | .inl a => s(root, v₁ a)
  | .inr (.inl b) => s(v₁ (s.parent₂ b), v₂ b)
  | .inr (.inr c) => s(v₂ (s.parent₃ c), v₃ c)

theorem childEdge_injective (s : Levels A B C) : Function.Injective (childEdge s) := by
  rintro (a | (b | c)) (a' | (b' | c')) h <;> simp_all [childEdge, Sym2.eq_iff, root, v₁, v₂, v₃]

private theorem adj₁ (s : Levels A B C) (a : A) : s.graph.Adj root (v₁ a) := Or.inr rfl
private theorem adj₂ (s : Levels A B C) (b : B) : s.graph.Adj (v₁ (s.parent₂ b)) (v₂ b) :=
  Or.inr rfl
private theorem adj₃ (s : Levels A B C) (c : C) : s.graph.Adj (v₂ (s.parent₃ c)) (v₃ c) :=
  Or.inr rfl

def rootPath (s : Levels A B C) : (v : Vertices A B C) → s.graph.Walk root v
  | .inl () => .nil
  | .inr (.inl a) => .cons (adj₁ s a) .nil
  | .inr (.inr (.inl b)) => .cons (adj₁ s _) (.cons (adj₂ s b) .nil)
  | .inr (.inr (.inr c)) => .cons (adj₁ s _) (.cons (adj₂ s _) (.cons (adj₃ s c) .nil))

theorem rootPath_simple (s : Levels A B C) (v : Vertices A B C) : (rootPath s v).IsPath := by
  rcases v with ⟨⟩ | (a | (b | c)) <;>
    simp [rootPath, Walk.cons_isPath_iff, root, v₁, v₂, v₃]

def pathTags (s : Levels A B C) : Vertices A B C → Finset (Tag A B C)
  | .inl _ => ∅
  | .inr (.inl a) => {.inl a}
  | .inr (.inr (.inl b)) => {.inl (s.parent₂ b), .inr (.inl b)}
  | .inr (.inr (.inr c)) => {.inl (s.parent₂ (s.parent₃ c)), .inr (.inl (s.parent₃ c)),
      .inr (.inr c)}

theorem rootPath_edges (s : Levels A B C) (v : Vertices A B C) :
    (rootPath s v).edges.toFinset = (pathTags s v).image (childEdge s) := by
  rcases v with ⟨⟩ | (a | (b | c)) <;> simp [rootPath, pathTags, childEdge, Walk.edges_cons]

variable [Fintype C]

def deep (s : Levels A B C) : Finset A := univ.image (fun c => s.parent₂ (s.parent₃ c))

private theorem parent_deep (s : Levels A B C) (c : C) : s.parent₂ (s.parent₃ c) ∈ deep s :=
  mem_image.mpr ⟨c, mem_univ _, rfl⟩

def usedDeep (s : Levels A B C) (M : Finset (Vertices A B C)) : Finset A :=
  (deep s).filter fun a => ∃ v ∈ M, Sum.inl a ∈ pathTags s v

private theorem used_of_path {s : Levels A B C} {M : Finset (Vertices A B C)}
    {a : A} {v : Vertices A B C} (hv : v ∈ M) (h : a ∈ deep s) (ha : .inl a ∈ pathTags s v) :
    a ∈ usedDeep s M := mem_filter.mpr ⟨h, v, hv, ha⟩

def residual (s : Levels A B C) : Vertices A B C → Finset (Tag A B C)
  | .inl _ => ∅
  | .inr (.inl a) => if a ∈ deep s then ∅ else {.inl a}
  | .inr (.inr (.inl b)) =>
    if s.parent₂ b ∈ deep s then {.inr (.inl b)} else {.inl (s.parent₂ b), .inr (.inl b)}
  | .inr (.inr (.inr c)) => {.inr (.inl (s.parent₃ c)), .inr (.inr c)}

/-- Eligible positions are precisely terminal leaves in deep clusters and
level-two vertices of shallow branches. A shallow branch has no level-three descendant. -/
def eligible (s : Levels A B C) : Vertices A B C → Prop
  | .inr (.inr (.inl b)) => s.parent₂ b ∉ deep s
  | .inr (.inr (.inr _)) => True
  | _ => False

theorem residual_size (s : Levels A B C) (v : Vertices A B C) :
    (residual s v).card ≤ 2 ∧ ((residual s v).card = 2 ↔ eligible s v) := by
  rcases v with ⟨⟩ | (a | (b | c))
  · simp [residual, eligible]
  · by_cases ha : a ∈ deep s <;> simp [residual, eligible, ha]
  · by_cases ha : s.parent₂ b ∈ deep s <;> simp [residual, eligible, ha]
  · simp [residual, eligible]

private def entryEdges (s : Levels A B C) (M : Finset (Vertices A B C)) :=
  (usedDeep s M).image (fun a => childEdge s (.inl a))

private def privateEdges (s : Levels A B C) (v : Vertices A B C) :=
  (residual s v).image (childEdge s)

private theorem entry_count (s : Levels A B C) (M : Finset (Vertices A B C)) :
    (entryEdges s M).card = (usedDeep s M).card :=
  card_image_of_injective _ ((childEdge_injective s).comp Sum.inl_injective)

private theorem private_count (s : Levels A B C) (v : Vertices A B C) :
    (privateEdges s v).card = (residual s v).card :=
  card_image_of_injective _ (childEdge_injective s)

private theorem path_cover (s : Levels A B C) (M : Finset (Vertices A B C)) {v : Vertices A B C}
    (hv : v ∈ M) : (rootPath s v).edges.toFinset ⊆ entryEdges s M ∪ privateEdges s v := by
  rw [rootPath_edges]
  intro e he
  obtain ⟨t, ht, rfl⟩ := mem_image.mp he
  have hTrunk {a : A} (ha : a ∈ deep s) (hpath : .inl a ∈ pathTags s v) :
      childEdge s (.inl a) ∈ entryEdges s M := mem_image.mpr ⟨a, used_of_path hv ha hpath, rfl⟩
  by_cases hres : t ∈ residual s v
  · exact mem_union_right _ (mem_image.mpr ⟨t, hres, rfl⟩)
  · apply mem_union_left
    obtain ⟨a, rfl, ha⟩ : ∃ a : A, t = .inl a ∧ a ∈ deep s := by
      rcases v with ⟨⟩ | (a | (b | c))
      · simp [pathTags] at ht
      · by_cases h : a ∈ deep s <;> simp_all [pathTags, residual]
      · by_cases h : s.parent₂ b ∈ deep s <;> simp_all [pathTags, residual]
      · simp [pathTags] at ht
        rcases ht with rfl | rfl | rfl
        · exact ⟨_, rfl, parent_deep s c⟩
        · simp [residual] at hres
        · simp [residual] at hres
    exact hTrunk ha ht

/-- The complete upper bound for arbitrary vertex subsets of the actual
three-level tree. Equality forces every deep branch to be met, every position
to be eligible, and the residual edges at distinct marks to be disjoint. -/
theorem bound_and_extremal_positions (s : Levels A B C) (hTree : s.graph.IsTree)
    (M : Finset (Vertices A B C)) :
    (Graph.steinerEdges hTree M).card ≤ 2 * M.card + (deep s).card ∧
    ((Graph.steinerEdges hTree M).card = 2 * M.card + (deep s).card →
      usedDeep s M = deep s ∧ (∀ v ∈ M, eligible s v) ∧
      Pairwise (fun u v : M => Disjoint (privateEdges s u.val) (privateEdges s v.val))) := by
  let p := fun a : M => rootPath s a.val
  have he : (entryEdges s M).card ≤ (deep s).card := by
    rw [entry_count]
    exact card_le_card (filter_subset _ _)
  have hr (a : M) : (privateEdges s a.val).card ≤ 2 := by
    rw [private_count]; exact (residual_size s _).1
  have h := RootPaths.steiner_bound_and_saturation hTree M root p
    (fun a => rootPath_simple s a.val) (entryEdges s M) _
    (fun a _ hm => path_cover s M a.property (List.mem_toFinset.mpr (List.mem_toFinset.mp hm))) he hr
  refine ⟨h.1, fun hmax => ?_⟩
  obtain ⟨hcard, hsize⟩ := h.2 hmax
  rw [entry_count] at hcard
  refine ⟨eq_of_subset_of_card_le (filter_subset _ _) hcard.ge, ?_, ?_⟩
  · intro a ha
    exact (residual_size s a).2.mp ((private_count s a).symm.trans (hsize ⟨a, ha⟩))
  · exact (RootPaths.steiner_saturation_disjoint hTree M root p
      (fun a => rootPath_simple s a.val) (entryEdges s M) _
      (fun a _ hm => path_cover s M a.property (List.mem_toFinset.mpr (List.mem_toFinset.mp hm)))
      he hr hmax).2

/-- Cluster identity of an eligible vertex. Central clusters and deep clusters
are indexed by their distinct parents on levels one and two. -/
def clusterKey (s : Levels A B C) : Vertices A B C → Option (A ⊕ B)
  | .inr (.inr (.inl b)) => some (.inl (s.parent₂ b))
  | .inr (.inr (.inr c)) => some (.inr (s.parent₃ c))
  | _ => none

private theorem disjoint_iff_diff_cluster (s : Levels A B C) {x y : Vertices A B C}
    (hx : eligible s x) (hy : eligible s y) (hne : x ≠ y) :
    Disjoint (privateEdges s x) (privateEdges s y) ↔ clusterKey s x ≠ clusterKey s y := by
  rw [privateEdges, privateEdges, Finset.disjoint_image (childEdge_injective s)]
  rcases x with ⟨⟩ | (a | (b | c)) <;> rcases y with ⟨⟩ | (a' | (b' | c')) <;>
    simp [eligible] at hx hy <;> try contradiction
  · have hb : b ≠ b' := by simpa using hne
    simp [residual, hx, hy, clusterKey, Finset.disjoint_left, hb]
  · have hdiff : b ≠ s.parent₃ c' := by
      intro he; exact hx (he ▸ parent_deep s c')
    simp [residual, hx, clusterKey, Finset.disjoint_left, hdiff]
  · have hdiff : s.parent₃ c ≠ b' := by
      intro he; exact hy (he ▸ parent_deep s c)
    simp [residual, hy, clusterKey, Finset.disjoint_left, hdiff]
  · have hcd : c ≠ c' := by simpa using hne
    simp [residual, clusterKey, Finset.disjoint_left, hcd]

private theorem residual_subset (s : Levels A B C) (v : Vertices A B C) :
    residual s v ⊆ pathTags s v := by
  rcases v with ⟨⟩ | (a | (b | c))
  · simp [residual, pathTags]
  · by_cases h : a ∈ deep s <;> simp [residual, pathTags, h]
  · by_cases h : s.parent₂ b ∈ deep s <;> simp [residual, pathTags, h]
  · simp [residual, pathTags]

private theorem path_partition (s : Levels A B C) (M : Finset (Vertices A B C)) :
    univ.biUnion (fun a : M => (rootPath s a.val).edges.toFinset) =
      entryEdges s M ∪ univ.biUnion (fun a : M => privateEdges s a.val) := by
  ext e
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp h
    rcases mem_union.mp (path_cover s M a.property ha) with h' | h'
    · exact mem_union_left _ h'
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ _, h'⟩)
  · intro h
    rcases mem_union.mp h with h' | h'
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h'
      obtain ⟨_, v, hv, ht⟩ := mem_filter.mp ha
      exact mem_biUnion.mpr ⟨⟨v, hv⟩, mem_univ _, by
        rw [rootPath_edges]; exact mem_image.mpr ⟨_, ht, rfl⟩⟩
    · obtain ⟨a, _, ha⟩ := mem_biUnion.mp h'
      obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨a, mem_univ _, by
        rw [rootPath_edges]; exact mem_image.mpr ⟨t, residual_subset s _ ht, rfl⟩⟩

private theorem entries_disjoint (s : Levels A B C) (M : Finset (Vertices A B C)) :
    Disjoint (entryEdges s M) (univ.biUnion (fun a : M => privateEdges s a.val)) := by
  apply Finset.disjoint_left.mpr
  intro e he hr
  obtain ⟨a, ha, rfl⟩ := mem_image.mp he
  obtain ⟨v, _, hv⟩ := mem_biUnion.mp hr
  obtain ⟨t, ht, ht'⟩ := mem_image.mp hv
  have hh : t = .inl a := childEdge_injective s ht'
  subst t
  have hd := (mem_filter.mp ha).1
  rcases v with ⟨v, _⟩
  rcases v with ⟨⟩ | (a' | (b | c))
  · simp [residual] at ht
  · by_cases h : a' ∈ deep s <;> simp_all [residual]
  · by_cases h : s.parent₂ b ∈ deep s <;> simp_all [residual]
  · simp [residual] at ht

private theorem used_deep_leaf (s : Levels A B C) (M : Finset (Vertices A B C))
    (hpos : ∀ v ∈ M, eligible s v) {a : A} (ha : a ∈ usedDeep s M) :
    ∃ c : C, v₃ c ∈ M ∧ s.parent₂ (s.parent₃ c) = a := by
  obtain ⟨hd, v, hv, hp⟩ := mem_filter.mp ha
  have h := hpos v hv
  rcases v with ⟨⟩ | (a' | (b | c))
  · simp [eligible] at h
  · simp [eligible] at h
  · simp [pathTags] at hp
    exact False.elim (h (hp ▸ hd))
  · simp [pathTags] at hp
    exact ⟨c, hv, hp.symm⟩

private def across (s : Levels A B C) (c d : C) : s.graph.Walk (v₃ c) (v₃ d) :=
  .cons (adj₃ s c).symm (.cons (adj₂ s _).symm (.cons (adj₁ s _).symm (rootPath s (v₃ d))))

omit [Fintype C] in
private theorem across_simple (s : Levels A B C) {c d : C}
    (h : s.parent₂ (s.parent₃ c) ≠ s.parent₂ (s.parent₃ d)) : (across s c d).IsPath := by
  have hb : s.parent₃ c ≠ s.parent₃ d := fun he => h (congrArg s.parent₂ he)
  have hc : c ≠ d := fun he => hb (congrArg s.parent₃ he)
  simp [across, rootPath, Walk.cons_isPath_iff, root, v₁, v₂, v₃, h, hb, hc]

omit [Fintype C] in
private theorem root_on_across (s : Levels A B C) (c d : C) : root ∈ (across s c d).support := by
  simp [across, rootPath, root, v₁, v₂, v₃]

/-- On a three-level tree with at least two deep branches, these are exactly
the marks attaining the bound: every deep branch is used, the marks are
cluster leaves, and each cluster supplies at most one leaf. -/
theorem extremal_iff (s : Levels A B C) (hTree : s.graph.IsTree) (hb : 2 ≤ (deep s).card)
    (M : Finset (Vertices A B C)) :
    (Graph.steinerEdges hTree M).card = 2 * M.card + (deep s).card ↔
      usedDeep s M = deep s ∧ (∀ v ∈ M, eligible s v) ∧
      Function.Injective (fun a : M => clusterKey s a.val) := by
  constructor
  · intro hmax
    obtain ⟨hu, hp, hd⟩ := (bound_and_extremal_positions s hTree M).2 hmax
    refine ⟨hu, hp, fun {a d} he => ?_⟩
    by_contra h
    exact ((disjoint_iff_diff_cluster s (hp _ a.property) (hp _ d.property)
      (fun hv => h (Subtype.ext hv))).mp (hd h)) he
  · rintro ⟨hu, hp, hc⟩
    obtain ⟨a, ha, b, hb', hab⟩ := Finset.one_lt_card.mp hb
    obtain ⟨c, hcm, hca⟩ := used_deep_leaf s M hp (hu ▸ ha)
    obtain ⟨d, hdm, hdb⟩ := used_deep_leaf s M hp (hu ▸ hb')
    let p := fun v : M => rootPath s v.val
    have hmerge := RootPaths.steiner_eq_root_paths hTree M root p (fun v => rootPath_simple s _)
      hcm hdm (across s c d) (across_simple s (by rwa [hca,hdb])) (root_on_across s c d)
    have hcanon : Graph.steinerEdges hTree M =
        univ.biUnion (fun v : M => (rootPath s v.val).edges.toFinset) := hmerge
    rw [hcanon, path_partition, card_union_of_disjoint (entries_disjoint s M), entry_count, hu]
    have hpair : (univ : Finset M).toSet.PairwiseDisjoint (fun v => privateEdges s v.val) := by
      intro a _ b _ hn
      exact (disjoint_iff_diff_cluster s (hp _ a.property) (hp _ b.property)
        (fun he => hn (Subtype.ext he))).mpr (fun he => hn (hc he))
    rw [card_biUnion hpair]
    have hsize (v : M) : (privateEdges s v.val).card = 2 :=
      (private_count s _).trans ((residual_size s _).2.mpr (hp _ v.property))
    simp [hsize, Nat.mul_comm, Nat.add_comm]

/-- The unrooted Steiner histogram counts exactly the classified vertex
subsets. This uses actual vertices of the graph of the two parent maps. -/
theorem extremal_histogram [Fintype A] [Fintype B]
    (s : Levels A B C) (hTree : s.graph.IsTree) (hb : 2 ≤ (deep s).card) (j : ℕ) :
    Graph.steinerCount hTree j (2*j + (deep s).card) =
    ((univ : Finset (Vertices A B C)).powersetCard j |>.filter (fun M =>
      usedDeep s M = deep s ∧ (∀ v ∈ M, eligible s v) ∧
      Function.Injective (fun a : M => clusterKey s a.val))).card := by
  unfold Graph.steinerCount
  congr 1
  ext M
  simp only [mem_filter]
  apply and_congr_right
  intro hM
  rw [← (mem_powersetCard.mp hM).2, extremal_iff s hTree hb M]

/-- The level graph is connected and has exactly one edge for each non-root vertex. -/
theorem levels_is_tree [Fintype A] [Fintype B] (s : Levels A B C) : s.graph.IsTree := by
  have hadj {v w : Vertices A B C} (h : s.parent v = some w) :
      ∃ t, childEdge s t = s(v,w) := by
    rcases v with ⟨⟩ | (a | (b | c))
    · cases h
    · cases h; exact ⟨.inl a, Sym2.eq_swap⟩
    · cases h; exact ⟨.inr (.inl b), Sym2.eq_swap⟩
    · cases h; exact ⟨.inr (.inr c), Sym2.eq_swap⟩
  have hedges : s.graph.edgeFinset = univ.image (childEdge s) := by
    ext e
    constructor
    · intro he
      rcases e with ⟨v,w⟩
      have ha : s.graph.Adj v w := by simpa using he
      rcases ha with h | h
      · obtain ⟨t, ht⟩ := hadj h
        exact mem_image.mpr ⟨t, mem_univ _, ht⟩
      · obtain ⟨t, ht⟩ := hadj h
        exact mem_image.mpr ⟨t, mem_univ _, ht.trans Sym2.eq_swap⟩
    · intro he
      obtain ⟨a, _, rfl⟩ := mem_image.mp he
      rcases a with a | (b | c)
      · exact mem_edgeFinset.mpr (adj₁ s a)
      · exact mem_edgeFinset.mpr (adj₂ s b)
      · exact mem_edgeFinset.mpr (adj₃ s c)
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · exact (connected_iff_exists_forall_reachable _).mpr ⟨root, fun v => (rootPath s v).reachable⟩
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedges,
      card_image_of_injective _ (childEdge_injective s), Nat.card_eq_fintype_card]
    simp [Tag, Vertices, Nat.add_comm]

private def depth : Vertices A B C → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

omit [Fintype C] in
private theorem depth_bound (v : Vertices A B C) : depth v ≤ 3 := by
  rcases v with ⟨⟩ | (_ | (_ | _)) <;> simp [depth]

omit [Fintype C] in
private theorem root_dist_le (s : Levels A B C) (v : Vertices A B C) :
    s.graph.dist root v ≤ depth v := by
  have hl : (rootPath s v).length = depth v := by
    rcases v with ⟨⟩ | (_ | (_ | _)) <;> rfl
  exact (SimpleGraph.dist_le (rootPath s v)).trans_eq hl

theorem two_deep_of_diameter_six [Fintype A] [Fintype B] (s : Levels A B C)
    (hd : s.graph.diam = 6) : 2 ≤ (deep s).card := by
  obtain ⟨v,w,hdist⟩ := s.graph.exists_dist_eq_diam
  rw [hd] at hdist
  have htri := (levels_is_tree s).isConnected.dist_triangle (u := v) (v := root) (w := w)
  rw [show s.graph.dist v root = s.graph.dist root v from SimpleGraph.dist_comm] at htri
  have hv := root_dist_le s v
  have hw := root_dist_le s w
  have hdv := depth_bound v
  have hdw := depth_bound w
  have hv3 : depth v = 3 := by omega
  have hw3 : depth w = 3 := by omega
  rcases v with ⟨⟩ | (a | (b | c)) <;> simp [depth] at hv3
  rcases w with ⟨⟩ | (a | (b | d)) <;> simp [depth] at hw3
  apply Finset.one_lt_card.mpr
  refine ⟨_, parent_deep s c, _, parent_deep s d, fun h => ?_⟩
  have mid : s.graph.Adj (v₁ (s.parent₂ (s.parent₃ c))) (v₂ (s.parent₃ d)) := by
    rw [h]; exact adj₂ s _
  let short : s.graph.Walk (v₃ c) (v₃ d) := .cons (adj₃ s c).symm
    (.cons (adj₂ s _).symm (.cons mid (.cons (adj₃ s d) .nil)))
  have hs : s.graph.dist (v₃ c) (v₃ d) ≤ 4 := SimpleGraph.dist_le short
  change s.graph.dist (v₃ c) (v₃ d) = 6 at hdist
  omega

/-- Every diameter-six level presentation satisfies the complete equivalence
and both geometric prerequisites follow from the two parent maps and diameter. -/
theorem diameter_six_extremal [Fintype A] [Fintype B] (s : Levels A B C)
    (hd : s.graph.diam = 6) (M : Finset (Vertices A B C)) :
    (Graph.steinerEdges (levels_is_tree s) M).card = 2 * M.card + (deep s).card ↔
      usedDeep s M = deep s ∧ (∀ v ∈ M, eligible s v) ∧
      Function.Injective (fun a : M => clusterKey s a.val) :=
  extremal_iff s (levels_is_tree s) (two_deep_of_diameter_six s hd) M

end
end DiameterSix.LevelsSteiner
