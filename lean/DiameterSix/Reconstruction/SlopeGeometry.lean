import DiameterSix.Reconstruction.SlopeData
import DiameterSix.Reconstruction.SignatureLeafyParameters
import DiameterSix.Reconstruction.GeometryArity

/-! Identify the data in the two-colour products with the actual centre and
deep-wing parameters, and read the joint arity/leaf-count table from the ordinary input. -/
namespace DiameterSix.Slope
open Classical Finset SimpleGraph Graph Assembly LevelsMarkings LevelsSteiner
open Geometry LeafySource BareComparison
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable (s : Levels A B C) (hd : s.graph.diam = 6)

theorem geometric_digits (v : Unit ⊕ (BareIndex s hd ⊕ LeafyIndex s hd)) :
    digits (clusterParent s hd) (presentCount s hd) v =
      univ.val.map (clusterParameter s (siteEquiv s hd v)) := by
  have e := congrArg (Multiset.map (fun q : ℕ => q-2)) (site_orders s hd v)
  simp only [ThreeSpin.terminalPool, Multiset.map_map, Function.comp_def, Nat.add_sub_cancel] at e
  rw [← e]
  unfold digits
  apply Multiset.map_congr (by apply congrArg Finset.val; ext; simp)
  intro c _
  change ThreeSpin.leafCount (leafParent s hd) (.inr c)-1 = countAt s hd (.inr c)+1-2
  rw [cluster_count]
  omega

theorem actualPool_eq : actualPool s hd = centralPool s := geometric_digits s hd (.inl ())

theorem actualDirect_eq : actualDirect s hd = countAt s hd (.inl none) := center_count s hd

theorem actualExcess_eq : actualExcess s hd = (Cuts.core (site s)).degree (.inl none)-1 := by
  let e : BareIndex s hd ⊕ LeafyIndex s hd ≃ Geometry.Wing s := Equiv.sumCompl _
  rw [actualExcess, actualPool_eq, coreDegree_centre, Fintype.card_congr e]

theorem actualWings_eq :
    actualWings s hd = univ.val.map (fun i : Geometry.Wing s =>
      (countAt s hd (.inl (some i)), sitePool s i)) := by
  let e : BareIndex s hd ⊕ LeafyIndex s hd ≃ Geometry.Wing s := Equiv.sumCompl _
  rw [← bag_reindex e]
  unfold actualWings wings
  apply Multiset.map_congr rfl
  rintro (i | j) _
  · rw [geometric_digits]
    exact Prod.ext (count_leafParent s hd _) rfl
  · rw [geometric_digits]
    exact Prod.ext (leafy_count s hd _) rfl

include hd in
private theorem sitePool_pos (i : Geometry.Wing s) : 0 < (sitePool s i).card := by
  have g := coreDegree_pivot s hd (some i)
  rw [coreDegree_wing] at g
  omega

theorem actualWings_pos (w : Wing) (h : w ∈ actualWings s hd) : 0 < w.2.card := by
  rw [actualWings_eq] at h
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
  exact sitePool_pos s hd i

theorem all_actual_pools :
    (actualWings s hd).map Prod.snd = deepPools s := by
  rw [actualWings_eq, Multiset.map_map]
  rfl

def encodeWing (w : WingParameters) : Wing := (w.directLeaves,w.clusters)

theorem encodeWing_injective : Function.Injective encodeWing := by
  rintro ⟨a,p⟩ ⟨b,q⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h
  rfl

theorem positive_actual :
    (actualWings s hd).filter (fun w => 0 < w.1) = (leafyWings s).map encodeWing := by
  let f (i : Geometry.Wing s) := (countAt s hd (.inl (some i)), sitePool s i)
  have h : (actualWings s hd).filter (fun w => 0 < w.1) =
      univ.val.map (fun i : LeafyIndex s hd => f i.val) := by
    rw [actualWings_eq]
    change (univ.val.map f).filter _ = _
    rw [Multiset.filter_map]
    conv_rhs => change univ.val.map (f ∘ (Subtype.val : LeafyIndex s hd → Geometry.Wing s))
    rw [←Multiset.map_map,univ_val_map_subtype_val]
    apply congrArg (Multiset.map f)
    change (univ.filter (fun i : Geometry.Wing s => 0 < (f i).1)).val = _
    apply congrArg Finset.val
    ext i
    simp [f,Nat.pos_iff_ne_zero]
  rw [h,leafyWings,Multiset.map_map,←bag_reindex (leafyEquiv s hd)]
  apply Multiset.map_congr rfl
  intro i _
  dsimp only [Function.comp_apply,encodeWing,f]
  change (countAt s hd (.inl (some i.val)),sitePool s i.val) =
    (Fintype.card (WingLeaf s (wing s i.val).val),wingPool s (wing s i.val).val)
  have hv : (Fintype.equivFin (DeepWing s)) (wing s i.val) = i.val := wingIndex_wing s i.val
  rw [wing_leafCount,←sitePool_eq_wingPool,hv]

def hubEntry (r : ℕ × ℕ) : Multiset (ℕ × ℕ) := if r.1 = 0 then 0 else {(r.1,r.2-1)}

theorem hubs_from_joint :
    ((CoreTypesGraph.jointTypes s.graph (levels_is_tree s) (card_gt_two s hd)).map hubEntry).sum =
      {((Cuts.core (site s)).degree (.inl none)-1,actualDirect s hd)} +
      (actualWings s hd).map wingType := by
  let row (v : CoreVertices s.graph) :=
    ((prunedGraph s.graph).degree v-1,CoreTypesGraph.leafCount (levelParent s hd) v+1)
  have l : ((CoreTypesGraph.jointTypes s.graph (levels_is_tree s) (card_gt_two s hd)).map hubEntry).sum =
      ∑ v, hubEntry (row v) := by
    simp only [CoreTypesGraph.jointTypes,CoreTypesGraph.degreeLeaves,Finset.sum,Multiset.map_map,
      Function.comp_def,row,levelParent]
  rw [l,←(coreEquiv s hd).sum_comp (fun v => hubEntry (row v)),Fintype.sum_sum_type,Fintype.sum_option]
  have terminal (c : Cluster s) : hubEntry (row (coreEquiv s hd (.inr c))) = 0 := by
    simp [row,hubEntry,prunedDegree,coreDegree_cluster]
  have root (o : Site s) : hubEntry (row (coreEquiv s hd (.inl o))) =
      {((Cuts.core (site s)).degree (.inl o)-1,countAt s hd (.inl o))} := by
    have pos := coreDegree_pivot s hd o
    simp [row,hubEntry,prunedDegree,countAt_eq_original,
      show (Cuts.core (site s)).degree (.inl o)-1 ≠ 0 by omega]
  simp_rw [terminal,root]
  rw [sum_const_zero,add_zero,actualDirect_eq,actualWings_eq,Multiset.map_map]
  congr 1
  simp_rw [coreDegree_wing,Nat.add_sub_cancel_left]
  simpa only [Finset.sum,Multiset.map_map,Function.comp_def,wingType] using
    Multiset.sum_map_singleton (univ.val.map (fun i : Geometry.Wing s =>
      ((sitePool s i).card,countAt s hd (.inl (some i)))))

end
end DiameterSix.Slope
