import DiameterSix.Reconstruction.GeometryPosition

/-! Read the bare degree rows with multiplicity. When the centre has a leaf
these rows give exactly the counts of actual terminal occurrences of the bare wings. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph Graph Assembly LevelsMarkings LevelsSteiner CoreTypesGraph
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Each wing root has one central edge and one edge per terminal occurrence. -/
theorem coreDegree_wing (s : Levels A B C) (i : Wing s) :
    (Cuts.core (site s)).degree (.inl (some i)) = 1 + (sitePool s i).card := by
  have he : (Cuts.core (site s)).neighborFinset (.inl (some i)) =
      ({none} : Finset (Site s)).disjSum (univ.filter (fun c => site s c = some i)) := by
    ext w
    rcases w with (_|o) | c
    · simp [Cuts.core,attachLeaves,Cuts.trunk]
    · simp [Cuts.core,attachLeaves,Cuts.trunk]
    · simp [Cuts.core,attachLeaves,eq_comm]
  rw [←card_neighborFinset_eq_degree,he,card_disjSum,card_singleton]
  congr 1
  simp only [sitePool,Multiset.card_map,←Finset.card_def,card_univ,Fintype.card_subtype]

/-- The centre is adjacent to each deep root and each shallow cluster centre. -/
theorem coreDegree_centre (s : Levels A B C) :
    (Cuts.core (site s)).degree (.inl none) = Fintype.card (Wing s) + (BareComparison.centralPool s).card := by
  let roots := univ.image (some : Wing s → Option (Wing s))
  have he : (Cuts.core (site s)).neighborFinset (.inl none) =
      roots.disjSum (univ.filter (fun c => site s c = none)) := by
    ext w
    rcases w with (_|o) | c
    · simp [Cuts.core,attachLeaves,Cuts.trunk,roots]
    · simp [Cuts.core,attachLeaves,Cuts.trunk,roots]
    · simp [Cuts.core,attachLeaves,eq_comm]
  rw [←card_neighborFinset_eq_degree,he,card_disjSum]
  have hs : roots.card = Fintype.card (Wing s) := by
    rw [show roots = univ.image (some : Wing s → Option _) from rfl,
      card_image_of_injective _ (fun _ _ h => Option.some.inj h),card_univ]
  rw [hs]
  congr 1
  simp only [BareComparison.centralPool,Multiset.card_map,←Finset.card_def,card_univ,Fintype.card_subtype]

abbrev BareWing (s : Levels A B C) (hd : s.graph.diam = 6) :=
  {i : Wing s // BareAt s hd (some i)}

def bareEntry (r : ℕ × ℕ) : Multiset ℕ := if r.2 = 1 then {r.1} else 0

theorem bare_pool_sizes_from_joint (s : Levels A B C) (hd : s.graph.diam = 6) :
    ((jointTypes s.graph (levels_is_tree s) (card_gt_two s hd)).map bareEntry).sum =
    (if BareAt s hd none then {((Cuts.core (site s)).degree (.inl none))-1} else 0) +
      univ.val.map (fun i : BareWing s hd => (sitePool s i.val).card) := by
  let f (v : CoreVertices s.graph) := bareEntry ((prunedGraph s.graph).degree v-1,
    leafCount (levelParent s hd) v+1)
  have he : ((jointTypes s.graph (levels_is_tree s) (card_gt_two s hd)).map bareEntry).sum =
      ∑ v, f v := by
    simp only [jointTypes,degreeLeaves,Multiset.map_map,Finset.sum,Function.comp_def,f,levelParent]
  rw [he, ← (coreEquiv s hd).sum_comp f, Fintype.sum_sum_type, Fintype.sum_option]
  have hz (c : Cluster s) : f (coreEquiv s hd (.inr c)) = 0 := by
    have hn := cluster_leafCount_pos s hd c
    simp [f,bareEntry,show leafCount (levelParent s hd) (coreEquiv s hd (.inr c)) ≠ 0 by omega]
  have hw (i : Wing s) : f (coreEquiv s hd (.inl (some i))) =
      if BareAt s hd (some i) then {(sitePool s i).card} else 0 := by
    simp [f,bareEntry,BareAt,prunedDegree,coreDegree_wing]
  simp_rw [hz,hw]
  rw [sum_const_zero,add_zero]
  congr 1
  · simp [f,bareEntry,BareAt,prunedDegree]
  · rw [←sum_filter,Finset.sum_subtype (p := fun i : Wing s => BareAt s hd (some i))
      (univ.filter (fun i => BareAt s hd (some i))) (fun i => by simp)]
    simpa only [Finset.sum,Multiset.map_map,Function.comp_def] using
      Multiset.sum_map_singleton (univ.val.map (fun i : BareWing s hd => (sitePool s i.val).card))

theorem bareWingCount (s : Levels A B C) (hd : s.graph.diam = 6) :
    bareCount s hd = (if BareAt s hd none then 1 else 0) + Fintype.card (BareWing s hd) := by
  rw [bareCount_eq,card_filter,Fintype.sum_option,Fintype.card_subtype]
  congr 1
  rw [card_filter]

variable {A' B' C' : Type*} [Fintype A'] [Fintype B'] [Fintype C']

/-- In both bare-centre and leafy-centre cases the bare-wing count matches
as soon as the centre's bare status is matched. -/
theorem bareWingCount_eq (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (he : t.graph.diam = 6)
    (hc : BareAt s hd none ↔ BareAt t he none) (hx : OrdinaryCSFEq s.graph t.graph) :
    Fintype.card (BareWing s hd) = Fintype.card (BareWing t he) := by
  have e := bareCount_eq_of_ordinaryCSFEq s t hd he hx
  rw [bareWingCount,bareWingCount,if_congr hc rfl rfl] at e
  exact Nat.add_left_cancel e

theorem bareArityBag (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (he : t.graph.diam = 6)
    (hs : ¬ BareAt s hd none) (ht : ¬ BareAt t he none) (hx : OrdinaryCSFEq s.graph t.graph) :
    univ.val.map (fun i : BareWing s hd => (sitePool s i.val).card) =
      univ.val.map (fun i : BareWing t he => (sitePool t i.val).card) := by
  have rs := bare_pool_sizes_from_joint s hd
  have rt := bare_pool_sizes_from_joint t he
  rw [if_neg hs,zero_add] at rs
  rw [if_neg ht,zero_add] at rt
  rw [←rs,←rt,jointTypes_of_ordinaryCSFEq s.graph t.graph (levels_is_tree s) (levels_is_tree t)
    (card_gt_two s hd) (card_gt_two t he) hx]

/-- The sum of the bare excesses splits into the centre excess and the
sum of the actual cluster counts of the bare wings. -/
theorem bareExcessPlusSum (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (he : t.graph.diam = 6)
    (hs : BareAt s hd none) (ht : BareAt t he none) (hx : OrdinaryCSFEq s.graph t.graph) :
    ((Cuts.core (site s)).degree (.inl none)-1) + (∑ i : BareWing s hd, (sitePool s i.val).card) =
      ((Cuts.core (site t)).degree (.inl none)-1) + (∑ i : BareWing t he, (sitePool t i.val).card) := by
  have rs := bare_pool_sizes_from_joint s hd
  have rt := bare_pool_sizes_from_joint t he
  rw [if_pos hs] at rs
  rw [if_pos ht] at rt
  rw [jointTypes_of_ordinaryCSFEq s.graph t.graph (levels_is_tree s) (levels_is_tree t)
    (card_gt_two s hd) (card_gt_two t he) hx,rt] at rs
  simpa only [Multiset.sum_add,Multiset.sum_singleton,Finset.sum] using congrArg Multiset.sum rs.symm

end
end DiameterSix.Geometry
