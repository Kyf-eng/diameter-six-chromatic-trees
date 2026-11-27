import DiameterSix.Reconstruction.SignatureBase
import DiameterSix.Reconstruction.CutsModel
import DiameterSix.CoreTypesGraph
import DiameterSix.ProperRecognition

/-! The vertices surviving the first pruning are the central star and the
actual cluster centres. This description also applies when some central
or wing vertices have direct original leaves. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph Graph Assembly LevelsSteiner LevelsMarkings
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
abbrev R : Vertices A B C := .inl ()
abbrev V₁ (a : A) : Vertices A B C := .inr (.inl a)
abbrev V₂ (b : B) : Vertices A B C := .inr (.inr (.inl b))
abbrev V₃ (c : C) : Vertices A B C := .inr (.inr (.inr c))

omit [Fintype A] [Fintype B] [Fintype C] in
theorem adj_root (s : Levels A B C) (v : Vertices A B C) :
    s.graph.Adj R v ↔ ∃ a, v = V₁ a := by
  rcases v with ⟨⟩ | (a | (b | c)) <;> simp [Levels.graph, Levels.parent]

omit [Fintype A] [Fintype B] [Fintype C] in
theorem adj_first (s : Levels A B C) (a : A) (v : Vertices A B C) :
    s.graph.Adj (V₁ a) v ↔ v = R ∨ ∃ b, s.parent₂ b = a ∧ v = V₂ b := by
  rcases v with ⟨⟩ | (a | (b | c)) <;> simp [Levels.graph, Levels.parent]

omit [Fintype A] [Fintype B] [Fintype C] in
theorem adj_second (s : Levels A B C) (b : B) (v : Vertices A B C) :
    s.graph.Adj (V₂ b) v ↔ v = V₁ (s.parent₂ b) ∨ ∃ c, s.parent₃ c = b ∧ v = V₃ c := by
  rcases v with ⟨⟩ | (a | (b | c)) <;> simp [Levels.graph, Levels.parent, eq_comm]

private theorem leaf_iff_unique_of_adj {V : Type*} {G : SimpleGraph V} {v u : V}
    (hu : G.Adj v u) : originalLeaf G v ↔ ∀ w, G.Adj v w → w = u :=
  ⟨fun h _ hw => h.unique hw hu, fun h => ⟨u, hu, h⟩⟩

omit [Fintype A] [Fintype B] [Fintype C] in
theorem leaf_first (s : Levels A B C) (a : A) :
    originalLeaf s.graph (V₁ a) ↔ ¬ ∃ b, s.parent₂ b = a := by
  rw [leaf_iff_unique_of_adj ((adj_first s a R).mpr (Or.inl rfl))]
  constructor
  · rintro h ⟨b,hb⟩
    exact Sum.noConfusion (h (V₂ b) ((adj_first s a _).mpr (.inr ⟨b,hb,rfl⟩)))
  · intro h w hw
    exact ((adj_first s a w).mp hw).elim id (fun ⟨b,hb,_⟩ => (h ⟨b,hb⟩).elim)

omit [Fintype A] [Fintype B] [Fintype C] in
theorem leaf_second (s : Levels A B C) (b : B) :
    originalLeaf s.graph (V₂ b) ↔ ¬ ∃ c, s.parent₃ c = b := by
  rw [leaf_iff_unique_of_adj ((adj_second s b _).mpr (Or.inl rfl))]
  constructor
  · rintro h ⟨c,hc⟩
    have e := h (V₃ c) ((adj_second s b _).mpr (.inr ⟨c,hc,rfl⟩))
    simp [V₃,V₁] at e
  · intro h w hw
    exact ((adj_second s b w).mp hw).elim id (fun ⟨c,hc,_⟩ => (h ⟨c,hc⟩).elim)

omit [Fintype A] [Fintype B] [Fintype C] in
theorem leaf_third (s : Levels A B C) (c : C) : originalLeaf s.graph (V₃ c) := by
  refine ⟨V₂ (s.parent₃ c), Or.inl rfl, ?_⟩
  rintro (⟨⟩ | (a | (b | j))) ha <;> simp_all [Levels.graph,Levels.parent,eq_comm]

theorem root_not_leaf (s : Levels A B C) (hd : s.graph.diam = 6) :
    ¬ originalLeaf s.graph R := by
  obtain ⟨a,_,b,_,hab⟩ := Finset.one_lt_card.mp (two_deep_of_diameter_six s hd)
  intro h
  have e := h.unique ((adj_root s _).mpr ⟨a,rfl⟩) ((adj_root s _).mpr ⟨b,rfl⟩)
  exact hab (by simpa using e)

omit [Fintype A] [Fintype B] in
theorem parent_deep (s : Levels A B C) (c : C) :
    s.parent₂ (s.parent₃ c) ∈ deep s := mem_image.mpr ⟨c,mem_univ _,rfl⟩

omit [Fintype A] [Fintype B] in
theorem deep_has_child (s : Levels A B C) {a : A} (ha : a ∈ deep s) :
    ∃ b, s.parent₂ b = a := by
  obtain ⟨c, _, hc⟩ := mem_image.mp ha
  exact ⟨s.parent₃ c, hc⟩

abbrev Wing (s : Levels A B C) := Fin (siteCount s)
def wing (s : Levels A B C) (i : Wing s) : DeepWing s :=
  (Fintype.equivFin (DeepWing s)).symm i
def wingIndex (s : Levels A B C) (a : DeepWing s) : Wing s :=
  Fintype.equivFin (DeepWing s) a

omit [Fintype A] [Fintype B] in
@[simp] theorem wingIndex_wing (s : Levels A B C) (i : Wing s) :
    wingIndex s (wing s i) = i := Equiv.apply_symm_apply _ _
omit [Fintype A] [Fintype B] in
@[simp] theorem wing_wingIndex (s : Levels A B C) (a : DeepWing s) :
    wing s (wingIndex s a) = a := Equiv.symm_apply_apply _ _

def shallowCluster (s : Levels A B C) (b : B) (h : s.parent₂ b ∉ deep s) : Cluster s :=
  ⟨some (.inl (s.parent₂ b)), V₂ b, h, rfl⟩
def deepCluster (s : Levels A B C) (c : C) : Cluster s :=
  ⟨some (.inr (s.parent₃ c)), V₃ c, True.intro, rfl⟩

omit [Fintype A] [Fintype B] in
theorem clusterCases (s : Levels A B C) {P : Cluster s → Prop}
    (sh : ∀ b h, P (shallowCluster s b h)) (dp : ∀ c, P (deepCluster s c))
    (j : Cluster s) : P j := by
  obtain ⟨k, v, hv, rfl⟩ := j
  rcases v with ⟨⟩ | (a | (b | c))
  · exact False.elim hv
  · exact False.elim hv
  · exact sh b hv
  · exact dp c

omit [Fintype A] [Fintype B] in
@[simp] theorem site_shallow (s : Levels A B C) (b : B) (h : s.parent₂ b ∉ deep s) :
    site s (shallowCluster s b h) = none := rfl

omit [Fintype A] [Fintype B] in
@[simp] theorem site_deep (s : Levels A B C) (c : C) :
    site s (deepCluster s c) = some (wingIndex s ⟨_,parent_deep s c⟩) := by
  simp [site, deepCluster, parent_deep, wingIndex]

abbrev K (s : Levels A B C) := Site s ⊕ Cluster s

/-- Image of the central star vertices in the original three-shell graph. -/
def pivot (s : Levels A B C) : Site s → Vertices A B C
  | none => R
  | some i => V₁ (wing s i).val

/-- The parent of a marked cluster leaf, read as a vertex, independently of its label. -/
def clusterVertex (s : Levels A B C) (c : Cluster s) : Vertices A B C :=
  match c.val with
  | some (.inl a) => V₁ a
  | some (.inr b) => V₂ b
  | none => R

def coreVertex (s : Levels A B C) : K s → Vertices A B C
  | .inl o => pivot s o
  | .inr j => clusterVertex s j

theorem pivot_nonleaf (s : Levels A B C) (hd : s.graph.diam = 6) (o : Site s) :
    ¬ originalLeaf s.graph (pivot s o) := by
  cases o with
  | none => exact root_not_leaf _ hd
  | some i => exact fun h => (leaf_first s _).mp h (deep_has_child s (wing s i).property)

omit [Fintype A] [Fintype B] in
theorem cluster_nonleaf (s : Levels A B C) (j : Cluster s) :
    ¬ originalLeaf s.graph (clusterVertex s j) := by
  induction j using clusterCases s with
  | sh b h => exact fun h' => (leaf_first s _).mp h' ⟨b,rfl⟩
  | dp c => exact fun h' => (leaf_second s _).mp h' ⟨c,rfl⟩

theorem coreVertex_nonleaf (s : Levels A B C) (hd : s.graph.diam = 6) (u : K s) :
    ¬ originalLeaf s.graph (coreVertex s u) := by
  cases u with
  | inl o => exact pivot_nonleaf _ hd o
  | inr j => exact cluster_nonleaf _ j

omit [Fintype A] [Fintype B] in
theorem coreVertex_surj (s : Levels A B C) (v : Vertices A B C) (hv : ¬originalLeaf s.graph v) :
    ∃ u, coreVertex s u = v := by
  rcases v with ⟨⟩ | (a | (b | c))
  · exact ⟨.inl none,rfl⟩
  · by_cases ha : a ∈ deep s
    · exact ⟨.inl (some (wingIndex s ⟨a,ha⟩)), by simp [coreVertex,pivot]⟩
    · obtain ⟨b, rfl⟩ := not_not.mp (fun h => hv ((leaf_first s _).mpr h))
      exact ⟨.inr (shallowCluster s b ha),rfl⟩
  · obtain ⟨c,rfl⟩ := not_not.mp (fun h => hv ((leaf_second s _).mpr h))
    exact ⟨.inr (deepCluster s c),rfl⟩
  · exact (hv (leaf_third s c)).elim

omit [Fintype A] [Fintype B] in
private theorem pivot_inj (s : Levels A B C) : Function.Injective (pivot s) := by
  rintro (_ | a) (_ | b) h <;> simp_all [pivot]
  exact (Fintype.equivFin _).symm.injective (Subtype.ext h)

omit [Fintype A] [Fintype B] in
private theorem clusterVertex_inj (s : Levels A B C) : Function.Injective (clusterVertex s) := by
  intro i j
  induction i using clusterCases s <;> induction j using clusterCases s <;>
    simp [clusterVertex,shallowCluster,deepCluster,Subtype.ext_iff]

omit [Fintype A] [Fintype B] in
private theorem pivot_ne_cluster (s : Levels A B C) (o : Site s) (c : Cluster s) :
    pivot s o ≠ clusterVertex s c := by
  cases o with
  | none => induction c using clusterCases s <;> simp [pivot,clusterVertex,shallowCluster,deepCluster]
  | some i =>
    induction c using clusterCases s with
    | sh b h =>
      intro he
      have ha : (wing s i).val = s.parent₂ b := by simpa [pivot,clusterVertex,shallowCluster] using he
      exact h (ha ▸ (wing s i).property)
    | dp c => simp [pivot,clusterVertex,deepCluster]

omit [Fintype A] [Fintype B] in
theorem coreVertex_injective (s : Levels A B C) : Function.Injective (coreVertex s) := by
  rintro (a|i) (b|j) h
  · exact congrArg Sum.inl (pivot_inj s h)
  · exact (pivot_ne_cluster s _ _ h).elim
  · exact (pivot_ne_cluster s _ _ h.symm).elim
  · exact congrArg Sum.inr (clusterVertex_inj s h)

def coreEquiv (s : Levels A B C) (hd : s.graph.diam = 6) :
    K s ≃ CoreVertices s.graph :=
  Equiv.ofBijective (fun u => ⟨coreVertex s u,coreVertex_nonleaf s hd u⟩)
    ⟨fun _ _ h => coreVertex_injective s (congrArg Subtype.val h), by
      rintro ⟨v,hv⟩
      obtain ⟨u,hu⟩ := coreVertex_surj s v hv
      exact ⟨u,Subtype.ext hu⟩⟩

@[simp] theorem coreEquiv_val (s : Levels A B C) (hd : s.graph.diam = 6) (k : K s) :
    (coreEquiv s hd k).val = coreVertex s k := rfl

omit [Fintype A] [Fintype B] in
private theorem pivot_adj_pivot (s : Levels A B C) (o p : Site s) :
    s.graph.Adj (pivot s o) (pivot s p) ↔ (Cuts.trunk (Wing s)).Adj o p := by
  cases o <;> cases p <;> simp [pivot,Levels.graph,Levels.parent,Cuts.trunk]

omit [Fintype A] [Fintype B] in
private theorem pivot_adj_cluster (s : Levels A B C) (o : Site s) (j : Cluster s) :
    s.graph.Adj (pivot s o) (clusterVertex s j) ↔ o = site s j := by
  induction j using clusterCases s with
  | sh b hb => cases o <;> simp [pivot,clusterVertex,shallowCluster,Levels.graph,Levels.parent,site]
  | dp c =>
    cases o with
    | none => simp [pivot,clusterVertex,deepCluster,Levels.graph,Levels.parent,site,parent_deep]
    | some i =>
      simp only [pivot,site_deep,Option.some.injEq]
      simp only [clusterVertex,deepCluster,Levels.graph,Levels.parent,Option.some.injEq,
        Sum.inr.injEq,Sum.inl.injEq,Sum.inl_ne_inr,false_or]
      constructor
      · intro e
        rw [← wingIndex_wing s i]
        exact congrArg (wingIndex s) (Subtype.ext e.symm)
      · intro e
        simp [e]

omit [Fintype A] [Fintype B] in
private theorem cluster_not_adj (s : Levels A B C) (i j : Cluster s) :
    ¬ s.graph.Adj (clusterVertex s i) (clusterVertex s j) := by
  induction i using clusterCases s <;> induction j using clusterCases s <;>
    simp [clusterVertex,shallowCluster,deepCluster,Levels.graph,Levels.parent]
  all_goals intro h; exact ‹s.parent₂ _ ∉ deep s› (h ▸ parent_deep s _)

/-- Isomorphism from the labelled terminal occurrences to the induced
nonleaf skeleton of a genuine diameter-six level graph. -/
def coreIso (s : Levels A B C) (hd : s.graph.diam = 6) :
    Cuts.core (site s) ≃g prunedGraph s.graph where
  toEquiv := coreEquiv s hd
  map_rel_iff' := by
    rintro (o|i) (p|j)
    · exact pivot_adj_pivot s o p
    · exact pivot_adj_cluster s o j
    · exact (s.graph.adj_comm _ _).trans (pivot_adj_cluster s p i)
    · exact iff_false_intro (cluster_not_adj s i j)

omit [Fintype A] [Fintype B] in
theorem eligible_originalLeaf (s : Levels A B C) {v : Vertices A B C} (h : eligible s v) :
    originalLeaf s.graph v := by
  rcases v with ⟨⟩ | (a | (b | c))
  · exact h.elim
  · exact h.elim
  · apply (leaf_second s b).mpr
    rintro ⟨c,rfl⟩
    exact h (parent_deep s c)
  · exact leaf_third _ _

theorem originalLeaf_eligible (s : Levels A B C) (hd : s.graph.diam = 6) (hb : BareLevels s)
    {v : Vertices A B C} (h : originalLeaf s.graph v) : eligible s v := by
  rcases v with ⟨⟩ | (a | (b | c))
  · exact (root_not_leaf s hd h).elim
  · exact ((leaf_first s a).mp h (hb.1 a)).elim
  · exact fun ha => (leaf_second s b).mp h (hb.2 b ha)
  · trivial

abbrev L (s : Levels A B C) := (c : Cluster s) × Leaf s c

/-- Under the bare-centre and bare-wing condition every original leaf
belongs to a unique shallow or deep cluster, including repeated orders. -/
def leafEquiv (s : Levels A B C) (hd : s.graph.diam = 6) (hb : BareLevels s) :
    L s ≃ OriginalLeaves s.graph where
  toFun l := ⟨l.2.val, eligible_originalLeaf s l.2.property.1⟩
  invFun v := ⟨⟨clusterKey s v.val,v.val,originalLeaf_eligible s hd hb v.property,rfl⟩,
      ⟨v.val,originalLeaf_eligible s hd hb v.property,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨k,hk⟩,⟨v,hv,he⟩⟩
    change clusterKey s v = k at he
    subst k
    rfl
  right_inv := fun _ => rfl

omit [Fintype A] [Fintype B] in
theorem leaf_at_cluster (s : Levels A B C) (j : Cluster s) (l : Leaf s j) :
    s.graph.Adj l.val (clusterVertex s j) := by
  rcases j with ⟨k,hk⟩
  rcases l with ⟨v,hv,he⟩
  change clusterKey s v = k at he
  subst k
  rcases v with ⟨⟩ | (a | (b | c))
  · exact False.elim hv
  · exact False.elim hv
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem card_gt_two (s : Levels A B C) (hd : s.graph.diam = 6) :
    2 < Fintype.card (Vertices A B C) := by
  have h := two_deep_of_diameter_six s hd
  have h' := card_le_univ (deep s)
  simp only [Vertices,Fintype.card_sum,Fintype.card_unit]
  omega

abbrev markedParent (s : Levels A B C) (l : L s) : K s := .inr l.1

/-- The isomorphism commutes with the actual, unique parent of every original leaf. -/
theorem originalParent_eq (s : Levels A B C) (hd : s.graph.diam = 6) (hb : BareLevels s)
    (l : L s) :
    originalParent s.graph (levels_is_tree s).isConnected (card_gt_two s hd) (leafEquiv s hd hb l) =
      coreEquiv s hd (markedParent s l) := by
  apply Subtype.ext
  apply (leafEquiv s hd hb l).property.unique
  · exact (leafEquiv s hd hb l).property.exists.choose_spec
  · exact leaf_at_cluster s l.1 l.2

/-- Reattach the original leaves to the resolved skeleton. Both layers of
pendant vertices carry their actual multiplicities. -/
def bareModelIso (s : Levels A B C) (hd : s.graph.diam = 6) (hb : BareLevels s) :
    attachLeaves (Cuts.core (site s)) (markedParent s) ≃g s.graph := by
  let e := coreIso s hd
  let f := leafEquiv s hd hb
  let p := originalParent s.graph (levels_is_tree s).isConnected (card_gt_two s hd)
  let et : attachLeaves (Cuts.core (site s)) (markedParent s) ≃g
      attachLeaves (prunedGraph s.graph) p := {
    toEquiv := Equiv.sumCongr e.toEquiv f
    map_rel_iff' := by
      rintro (u|l) (v|m)
      · exact e.map_adj_iff
      · change coreEquiv s hd u = p (f m) ↔ _
        dsimp only [p,f]
        rw [originalParent_eq s hd hb]
        exact (coreEquiv s hd).injective.eq_iff
      · change coreEquiv s hd v = p (f l) ↔ _
        dsimp only [p,f]
        rw [originalParent_eq s hd hb]
        exact (coreEquiv s hd).injective.eq_iff
      · exact Iff.rfl }
  exact et.trans (pruningIso s.graph (levels_is_tree s).isConnected (card_gt_two s hd))

end
end DiameterSix.Geometry
