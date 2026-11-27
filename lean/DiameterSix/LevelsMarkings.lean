import DiameterSix.LevelsSteiner
import DiameterSix.ExtremalMarkings
import DiameterSix.SpinLeaves
import Mathlib.Data.Finset.Option

/-!
# Reindexing unrooted extremal vertex sets by their actual stars and leaves

A cluster is a cluster key attained by an eligible vertex. Its fibre consists
of its actual eligible leaf vertices. The two maps below choose an optional
element from each fibre and recover the corresponding finite vertex subset.
The fibre cardinal minus one is the cluster-order-minus-two convention.
-/

namespace DiameterSix.LevelsMarkings

open Classical Finset SimpleGraph DiameterSix.Assembly DiameterSix.LevelsSteiner
open scoped BigOperators
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
local instance (priority := 10000) : DecidableEq (Vertices A B C) := Classical.decEq _

abbrev Cluster (s : Levels A B C) := {k : Option (A ⊕ B) //
  ∃ v : Vertices A B C, eligible s v ∧ clusterKey s v = k}

abbrev Leaf (s : Levels A B C) (c : Cluster s) :=
  {v : Vertices A B C // eligible s v ∧ clusterKey s v = c.val}

abbrev Section (s : Levels A B C) := (c : Cluster s) → Option (Leaf s c)

private def own (s : Levels A B C) (v : Vertices A B C) (hv : eligible s v) : Cluster s :=
  ⟨clusterKey s v, v, hv, rfl⟩

private def piece (s : Levels A B C) (P : Section s) (c : Cluster s) :
    Finset (Vertices A B C) := (P c).toFinset.image Subtype.val

def vertices (s : Levels A B C) (P : Section s) : Finset (Vertices A B C) :=
  univ.biUnion (piece s P)

omit [Fintype A] [Fintype B] in
private theorem mem_piece {s : Levels A B C} {P : Section s} {c : Cluster s} {v} :
    v ∈ piece s P c ↔ ∃ l : Leaf s c, P c = some l ∧ l.val = v := by
  cases h : P c <;> simp [piece, h, eq_comm]

private theorem mem_vertices {s : Levels A B C} {P : Section s} {v} :
    v ∈ vertices s P ↔ ∃ (c : Cluster s) (l : Leaf s c), P c = some l ∧ l.val = v := by
  simp only [vertices, mem_biUnion, mem_univ, true_and, mem_piece]

private theorem mem_at (s : Levels A B C) (P : Section s) (c : Cluster s) (l : Leaf s c) :
    l.val ∈ vertices s P ↔ P c = some l := by
  constructor
  · intro hv
    obtain ⟨t, z, hz, he⟩ := mem_vertices.mp hv
    have hc : t = c := Subtype.ext (z.property.2.symm.trans ((congrArg (clusterKey s) he).trans l.property.2))
    subst t
    have hzl : z = l := Subtype.ext he
    simpa [hzl] using hz
  · exact fun h => mem_vertices.mpr ⟨c,l,h,rfl⟩

private theorem eligible_vertices (s : Levels A B C) (P : Section s) :
    ∀ v ∈ vertices s P, eligible s v := by
  intro v hv
  obtain ⟨_, l, _, rfl⟩ := mem_vertices.mp hv
  exact l.property.1

private theorem injective_vertices (s : Levels A B C) (P : Section s) :
    Function.Injective (fun v : vertices s P => clusterKey s v.val) := by
  rintro ⟨v, hv⟩ ⟨w, hw⟩ h
  obtain ⟨c, l, hl, rfl⟩ := mem_vertices.mp hv
  obtain ⟨d, m, hm, rfl⟩ := mem_vertices.mp hw
  have he : c = d := Subtype.ext (l.property.2.symm.trans (h.trans m.property.2))
  subst d
  have he' := Option.some.inj (hl.symm.trans hm)
  exact Subtype.ext (congrArg (fun z : Leaf s c => z.val) he')

/-- Pick the unique selected element of each nonempty cluster fibre. -/
def choices (s : Levels A B C) (M : Finset (Vertices A B C)) : Section s :=
  fun c => if h : ∃ l : Leaf s c, l.val ∈ M then some h.choose else none

private theorem choices_vertices (s : Levels A B C) (P : Section s) :
    choices s (vertices s P) = P := by
  funext c
  unfold choices
  split_ifs with h
  · exact ((mem_at s P c h.choose).mp h.choose_spec).symm
  · cases he : P c with
    | none => rfl
    | some l => exact False.elim (h ⟨l, (mem_at s P c l).mpr he⟩)

private theorem vertices_choices (s : Levels A B C) (M : Finset (Vertices A B C))
    (hel : ∀ v ∈ M, eligible s v) (hin : Function.Injective (fun a : M => clusterKey s a.val)) :
    vertices s (choices s M) = M := by
  ext v
  constructor
  · intro hv
    obtain ⟨c, l, h, rfl⟩ := mem_vertices.mp hv
    unfold choices at h
    split_ifs at h with hex
    · cases Option.some.inj h
      exact hex.choose_spec
  · intro hv
    let c := own s v (hel v hv)
    let l : Leaf s c := ⟨v, hel v hv, rfl⟩
    have hex : ∃ z : Leaf s c, z.val ∈ M := ⟨l,hv⟩
    have he : (hex.choose : Leaf s c).val = v :=
      congrArg Subtype.val (@hin ⟨_, hex.choose_spec⟩ ⟨v,hv⟩ hex.choose.property.2)
    refine mem_vertices.mpr ⟨c,hex.choose,?_,he⟩
    simp [choices, hex]

private def optionSize {L : Type*} : Option L → ℕ
  | none => 0
  | some _ => 1

private theorem vertices_card (s : Levels A B C) (P : Section s) :
    (vertices s P).card = ∑ c, optionSize (P c) := by
  have hpair : (univ : Finset (Cluster s)).toSet.PairwiseDisjoint (piece s P) := by
    intro c _ d _ hcd
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨l, _, rfl⟩ := mem_piece.mp hv
    obtain ⟨m, _, he⟩ := mem_piece.mp hw
    exact hcd (Subtype.ext (l.property.2.symm.trans ((congrArg (clusterKey s) he.symm).trans m.property.2)))
  rw [vertices, Finset.card_biUnion hpair]
  apply Finset.sum_congr rfl
  intro c _
  cases h : P c <;> simp [piece, h, optionSize]

abbrev DeepWing (s : Levels A B C) := {a // a ∈ deep s}
abbrev siteCount (s : Levels A B C) := Fintype.card (DeepWing s)
abbrev Site (s : Levels A B C) := Option (Fin (siteCount s))

def site (s : Levels A B C) (c : Cluster s) : Site s :=
  match c.val with
  | some (.inr b) => if h : s.parent₂ b ∈ deep s
    then some (Fintype.equivFin (DeepWing s) ⟨s.parent₂ b, h⟩) else none
  | _ => none

abbrev At (s : Levels A B C) (w : Site s) := {c : Cluster s // site s c = w}

/-- Each digit is the number of actual leaves in this cluster minus one. -/
def clusterParameter (s : Levels A B C) (w : Site s) (c : At s w) : ℕ :=
  Fintype.card (Leaf s c.val) - 1

private def leafEquiv (s : Levels A B C) (c : Cluster s) :
    Leaf s c ≃ Fin (Fintype.card (Leaf s c) - 1 + 1) := by
  have h : Nonempty (Leaf s c) := by
    obtain ⟨v, hv, he⟩ := c.property
    exact ⟨⟨v, hv, he⟩⟩
  have hp := Fintype.card_pos_iff.mpr h
  exact (Fintype.equivFin _).trans (finCongr (by omega))

def indexEquiv (s : Levels A B C) :
    Section s ≃ ExtremalMarkings.Marking (clusterParameter s) where
  toFun P w c := (P c.val).map (leafEquiv s c.val)
  invFun M c := (M (site s c) ⟨c,rfl⟩).map (leafEquiv s c).symm
  left_inv P := by
    funext c
    cases h : P c <;> simp [h]
  right_inv M := by
    funext w c
    rcases c with ⟨c, rfl⟩
    cases h : M (site s c) ⟨c,rfl⟩ <;> simp [h]

private theorem index_card (s : Levels A B C) (P : Section s) :
    ExtremalMarkings.markCount (indexEquiv s P) = (vertices s P).card := by
  rw [vertices_card]
  have hs : ∀ (w : Site s) (c : At s w),
      ExtremalMarkings.chosen (indexEquiv s P w c) = optionSize (P c.val) := by
    intro w c
    change ExtremalMarkings.chosen ((P c.val).map (leafEquiv s c.val)) = optionSize (P c.val)
    cases h : P c.val <;> rfl
  simp only [ExtremalMarkings.markCount, ExtremalMarkings.poolCount, hs]
  rw [← Fintype.sum_sigma' (fun (w : Site s) (c : At s w) => optionSize (P c.val))]
  exact (Equiv.sigmaFiberEquiv (site s)).sum_comp (fun c => optionSize (P c))

private def Hits (s : Levels A B C) (P : Section s) (w : Fin (siteCount s)) : Prop :=
  ∃ (c : At s (some w)) (l : Leaf s c.val), P c.val = some l

private theorem index_admissible (s : Levels A B C) (P : Section s) :
    ExtremalMarkings.admissible (indexEquiv s P) ↔ ∀ w, Hits s P w := by
  constructor
  · intro h w
    by_contra hnone
    apply h w
    funext c
    change (P c.val).map (leafEquiv s c.val) = none
    cases he : P c.val with
    | none => rfl
    | some l => exact False.elim (hnone ⟨c,l,he⟩)
  · intro hit w he
    obtain ⟨c,l,hl⟩ := hit w
    have h' := congrFun he c
    change (P c.val).map (leafEquiv s c.val) = none at h'
    simp [hl] at h'

omit [Fintype A] [Fintype B] in
private theorem entry_iff_site (s : Levels A B C) (c : Cluster s) (l : Leaf s c) (a : DeepWing s) :
    Sum.inl a.val ∈ pathTags s l.val ↔ site s c = some (Fintype.equivFin (DeepWing s) a) := by
  rcases c with ⟨k,hk⟩
  rcases l with ⟨v,hv,he⟩
  change clusterKey s v = k at he
  subst k
  rcases v with ⟨⟩ | (d | (b | z))
  · simp [eligible] at hv
  · simp [eligible] at hv
  · have hd : a.val ≠ s.parent₂ b := fun h => hv (h ▸ a.property)
    simp [pathTags, site, clusterKey, hd]
  · have hd : s.parent₂ (s.parent₃ z) ∈ deep s := mem_image.mpr ⟨z, mem_univ _, rfl⟩
    simp [pathTags, site, clusterKey, hd, Subtype.ext_iff, eq_comm]

private theorem covers_iff (s : Levels A B C) (P : Section s) :
    usedDeep s (vertices s P) = deep s ↔ ExtremalMarkings.admissible (indexEquiv s P) := by
  rw [index_admissible]
  constructor
  · intro h w
    let a := (Fintype.equivFin (DeepWing s)).symm w
    have ha : a.val ∈ usedDeep s (vertices s P) := by rw [h]; exact a.property
    obtain ⟨_,v,hv,hen⟩ := mem_filter.mp ha
    obtain ⟨c,l,hp,rfl⟩ := mem_vertices.mp hv
    have hw : site s c = some w := by simpa [a] using (entry_iff_site s c l a).mp hen
    exact ⟨⟨c,hw⟩,l,hp⟩
  · intro hall
    apply Finset.Subset.antisymm (filter_subset _ _)
    intro a ha
    let d : DeepWing s := ⟨a,ha⟩
    obtain ⟨c,l,hp⟩ := hall (Fintype.equivFin _ d)
    exact mem_filter.mpr ⟨ha,l.val,(mem_at _ _ _ _).mpr hp,
      (entry_iff_site s c.val l d).mpr c.property⟩

private def geometricSets (s : Levels A B C) (j : ℕ) : Finset (Finset (Vertices A B C)) :=
  ((univ : Finset (Vertices A B C)).powersetCard j).filter fun M =>
    usedDeep s M = deep s ∧ (∀ v ∈ M, eligible s v) ∧
    Function.Injective (fun a : M => clusterKey s a.val)

private def indexedMarks (s : Levels A B C) (j : ℕ) :
    Finset (ExtremalMarkings.Marking (clusterParameter s)) :=
  univ.filter fun T => ExtremalMarkings.admissible T ∧ ExtremalMarkings.markCount T = j

private theorem geom_mem {s : Levels A B C} {j : ℕ} {M} :
    M ∈ geometricSets s j ↔ M.card = j ∧ usedDeep s M = deep s ∧ (∀ v ∈ M, eligible s v) ∧
    Function.Injective (fun a : M => clusterKey s a.val) := by
  simp [geometricSets]

private theorem index_mem {s : Levels A B C} {j : ℕ} {T} :
    T ∈ indexedMarks s j ↔ ExtremalMarkings.admissible T ∧ ExtremalMarkings.markCount T = j := by
  simp [indexedMarks]

/-- An actual finite bijection, at a prescribed marking size, between extremal
vertex subsets and admissible optional labelled leaves in the cluster fibres. -/
def markingEquiv (s : Levels A B C) (j : ℕ) :
    ↥(geometricSets s j) ≃ ↥(indexedMarks s j) where
  toFun M := ⟨indexEquiv s (choices s M.val), by
    obtain ⟨hcard,hu,hel,hin⟩ := geom_mem.mp M.property
    have he := vertices_choices s M.val hel hin
    exact index_mem.mpr ⟨(covers_iff s _).mp (by rw [he, hu]), by rw [index_card, he, hcard]⟩⟩
  invFun T := ⟨vertices s ((indexEquiv s).symm T.val), by
    let P := (indexEquiv s).symm T.val
    have hPT : indexEquiv s P = T.val := (indexEquiv s).apply_symm_apply _
    obtain ⟨ha,hj⟩ := index_mem.mp T.property
    exact geom_mem.mpr ⟨(index_card s P).symm.trans (hPT ▸ hj),
      (covers_iff s P).mpr (hPT ▸ ha), eligible_vertices s P, injective_vertices s P⟩⟩
  left_inv M := by
    apply Subtype.ext
    change vertices s ((indexEquiv s).symm (indexEquiv s (choices s M.val))) = M.val
    rw [Equiv.symm_apply_apply]
    exact vertices_choices _ _ (geom_mem.mp M.property).2.2.1 (geom_mem.mp M.property).2.2.2
  right_inv T := by
    apply Subtype.ext
    change indexEquiv s (choices s (vertices s ((indexEquiv s).symm T.val))) = T.val
    rw [choices_vertices, Equiv.apply_symm_apply]

/-- The primary Steiner bridge. The histogram from ordinary unrooted cut data
on a diameter-six level graph gives exactly the central polynomial times all
of the nonempty wing polynomials, coefficient by coefficient. -/
theorem steiner_coefficient (s : Levels A B C) (hd : s.graph.diam = 6) (j : ℕ) :
    (Graph.steinerCount (levels_is_tree s) j (2*j + (deep s).card) : ℚ) =
      (BareWings.poolPoly (Finset.univ.val.map (clusterParameter s none)) *
       BareWings.steinerWingProduct (fun i => Finset.univ.val.map (clusterParameter s (some i)))).coeff j := by
  calc
    _ = ((geometricSets s j).card : ℚ) := congrArg Nat.cast
      (extremal_histogram s (levels_is_tree s) (two_deep_of_diameter_six s hd) j)
    _ = ((indexedMarks s j).card : ℚ) := congrArg Nat.cast
      (by simpa only [Fintype.card_coe] using Fintype.card_congr (markingEquiv s j))
    _ = _ := by
      refine Eq.trans ?_ (ExtremalMarkings.extremal_coefficient (clusterParameter s) j).symm
      apply congrArg Nat.cast
      apply congrArg Finset.card
      ext T
      simp only [indexedMarks, mem_filter, mem_univ, true_and]

/-- Steiner excesses at nonempty levels with positive multiplicity. -/
def steinerExcess (s : Levels A B C) : Set ℕ :=
  {m | ∃ j d, 0 < j ∧ 0 < Graph.steinerCount (levels_is_tree s) j d ∧ m = d - 2*j}

private theorem pos_iff_marks (s : Levels A B C) (j d : ℕ) :
    0 < Graph.steinerCount (levels_is_tree s) j d ↔ ∃ M : Finset (Vertices A B C),
      M.card = j ∧ (Graph.steinerEdges (levels_is_tree s) M).card = d := by
  simp [Graph.steinerCount, Finset.card_pos, Finset.Nonempty]

private def pickLeaf (s : Levels A B C) (c : Cluster s) : Leaf s c :=
  ⟨c.property.choose, c.property.choose_spec⟩

omit [Fintype A] [Fintype B] in
private theorem allSitesHit (s : Levels A B C) :
    ∀ w, Hits s (fun c => some (pickLeaf s c)) w := by
  intro w
  let a := (Fintype.equivFin (DeepWing s)).symm w
  obtain ⟨z, _, hz⟩ := mem_image.mp a.property
  let v : Vertices A B C := .inr (.inr (.inr z))
  have hv : eligible s v := True.intro
  let c := own s v hv
  let l : Leaf s c := ⟨v, hv, rfl⟩
  have hent : Sum.inl a.val ∈ pathTags s l.val := by simp [l, v, pathTags, hz]
  have hw : site s c = some w := by simpa [a] using (entry_iff_site s c l a).mp hent
  exact ⟨⟨c, hw⟩, pickLeaf s c, rfl⟩

/-- The sharp Steiner excess among nonempty marked sets is exactly the
number of deep wings. Choosing one leaf from each cluster attains it. -/
theorem deep_isGreatest (s : Levels A B C) (hd : s.graph.diam = 6) :
    IsGreatest (steinerExcess s) (deep s).card := by
  let P : Section s := fun c => some (pickLeaf s c)
  let M := vertices s P
  have hu : usedDeep s M = deep s := (covers_iff s P).mpr
    ((index_admissible s P).mpr (allSitesHit s))
  constructor
  · have hj : 0 < M.card := by
      by_contra hn
      have hM : M = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hn)
      have he : deep s = ∅ := by rw [← hu, hM]; simp [usedDeep]
      have hb := two_deep_of_diameter_six s hd
      simp [he] at hb
    have hm := (diameter_six_extremal s hd M).mpr ⟨hu, eligible_vertices s P, injective_vertices s P⟩
    exact ⟨M.card, 2*M.card + (deep s).card, hj, (pos_iff_marks _ _ _).mpr ⟨M,rfl,hm⟩, by omega⟩
  · rintro e ⟨j,d,_,hp,rfl⟩
    obtain ⟨M, hj, hm⟩ := (pos_iff_marks s j d).mp hp
    have hbound := (bound_and_extremal_positions s (levels_is_tree s) M).1
    omega

variable {A' B' C' : Type*} [Fintype A'] [Fintype B'] [Fintype C']

/-- Ordinary CSF equality already matches the number of deep branches. -/
theorem deep_card_eq_of_ordinaryCSFEq (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (h : Graph.OrdinaryCSFEq s.graph t.graph) :
    (deep s).card = (deep t).card := by
  have hd' := (Graph.diam_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree t) h).symm.trans hd
  have eqn : steinerExcess s = steinerExcess t := by
    ext e
    constructor <;> rintro ⟨j,d,hj,hp,he⟩ <;> refine ⟨j,d,hj,?_,he⟩
    · rwa [← Graph.steinerCount_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree t) h hj d]
    · rwa [Graph.steinerCount_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree t) h hj d]
  have hs := deep_isGreatest s hd
  rw [eqn] at hs
  exact hs.unique (deep_isGreatest t hd')

/-- The central and deep-star polynomial product is an invariant of the
ordinary CSF on diameter-six level graphs, including its constant term. -/
theorem product_eq_of_ordinaryCSFEq (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (h : Graph.OrdinaryCSFEq s.graph t.graph) :
    BareWings.poolPoly (Finset.univ.val.map (clusterParameter s none)) *
      BareWings.steinerWingProduct (fun i => Finset.univ.val.map (clusterParameter s (some i))) =
    BareWings.poolPoly (Finset.univ.val.map (clusterParameter t none)) *
      BareWings.steinerWingProduct (fun i => Finset.univ.val.map (clusterParameter t (some i))) := by
  have hd' := (Graph.diam_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree t) h).symm.trans hd
  have hb := deep_card_eq_of_ordinaryCSFEq s t hd h
  apply Polynomial.ext
  intro j
  rw [← steiner_coefficient s hd, ← steiner_coefficient t hd', hb]
  apply congrArg Nat.cast
  by_cases hj : 0 < j
  · exact Graph.steinerCount_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree t) h hj _
  · have hj' := Nat.eq_zero_of_not_pos hj
    subst j
    have hn : 0 ≠ (deep t).card := by have := two_deep_of_diameter_six t hd'; omega
    simp [Graph.steinerCount, Graph.steinerEdges, Finset.filter_singleton, hn]

private def levelData (s : Levels A B C) : ℕ × Polynomial ℚ :=
  ((deep s).card, BareWings.poolPoly (Finset.univ.val.map (clusterParameter s none)) *
    BareWings.steinerWingProduct (fun i => Finset.univ.val.map (clusterParameter s (some i))))

private theorem levelData_eq (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (he : Graph.OrdinaryCSFEq s.graph t.graph) :
    levelData s = levelData t :=
  Prod.ext (deep_card_eq_of_ordinaryCSFEq s t hd he) (product_eq_of_ordinaryCSFEq s t hd he)

/-- The deep-wing count and extremal cluster polynomial computed from the
actual distance shells of the unique centre of an unrooted diameter-six tree. -/
def centerSteinerData {V : Type*} [Fintype V] (G : SimpleGraph V) (g : G.IsTree)
    (d : G.diam = 6) : ℕ × Polynomial ℚ :=
  levelData (levelsOfTree G g.isConnected (diameterSixCentre g d).exists.choose)

/-- The original proper-coloring definition of equal CSFs forces equality of
these actual central data with those of any finite unrooted comparison tree. -/
theorem centerSteinerData_eq_of_ordinaryCSFEq {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree) (d : G.diam = 6)
    (hx : Graph.OrdinaryCSFEq G H) :
    centerSteinerData G g d = centerSteinerData H h
      ((Graph.diam_eq_of_ordinaryCSFEq g h hx).symm.trans d) := by
  let e := (Graph.diam_eq_of_ordinaryCSFEq g h hx).symm.trans d
  let r := (diameterSixCentre g d).exists
  let u := (diameterSixCentre h e).exists
  let s := levelsOfTree G g.isConnected r.choose
  let t := levelsOfTree H h.isConnected u.choose
  have hs : Graph.OrdinaryCSFEq s.graph G := Graph.ordinaryCSFEq_of_iso (treeLevelIso G g r.choose r.choose_spec)
  have ht : Graph.OrdinaryCSFEq t.graph H := Graph.ordinaryCSFEq_of_iso (treeLevelIso H h u.choose u.choose_spec)
  have hd : s.graph.diam = 6 := (Graph.diam_eq_of_ordinaryCSFEq (levels_is_tree s) g hs).trans d
  have he : Graph.OrdinaryCSFEq s.graph t.graph := fun n => (hs n).trans ((hx n).trans (ht n).symm)
  exact levelData_eq s t hd he

end
end DiameterSix.LevelsMarkings
