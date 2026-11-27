import DiameterSix.Reconstruction.GeometryNeighbours
import DiameterSix.Reconstruction.GeometryArity

/-! Locate the unique bare pivot in the true centre-and-wing star. Its
positive-excess neighbour rows represent the adjacent hubs. A bare wing
therefore reads both the centre type and every terminal in that wing. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph Graph Assembly LevelsMarkings LevelsSteiner CoreTypesGraph
noncomputable section
variable {A B C A' B' C' : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C']

abbrev pivotRow (s : Levels A B C) (hd : s.graph.diam = 6) (o : Site s) :=
  (leafCount (levelParent s hd) (coreEquiv s hd (.inl o)) + 1,(Cuts.core (site s)).degree (.inl o)-1)

private theorem sum_singletons {I D : Type*} (S : Finset I) (f : I → D) :
    ∑ i ∈ S, ({f i} : Multiset D) = S.val.map f := by
  simpa only [Finset.sum, Multiset.map_map,Function.comp_def] using Multiset.sum_map_singleton (S.val.map f)

private theorem rows_as_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (n : V → ℕ) (b : V) :
    neighbourTypes G n b = ∑ v, if G.Adj b v then {(n v+1,G.degree v-1)} else 0 := by
  have he : G.neighborFinset b = univ.filter (G.Adj b) := by ext v; simp
  rw [neighbourTypes,←sum_filter,sum_singletons,he]

def nearbyHubs (s : Levels A B C) (hd : s.graph.diam = 6) (o : Site s) :
    Multiset (ℕ × ℕ) :=
  match o with
  | none => univ.val.map (fun i => pivotRow s hd (some i))
  | some _ => {pivotRow s hd none}

/-- Complete neighbour bag, including one terminal row per cluster at the
prescribed site. This geometric identity allows arbitrary direct leaves. -/
theorem pivot_neighbourTypes (s : Levels A B C) (hd : s.graph.diam = 6) (o : Site s) :
    neighbourTypes (prunedGraph s.graph) (leafCount (levelParent s hd)) (coreEquiv s hd (.inl o)) =
    nearbyHubs s hd o + univ.val.map (fun c : At s o => (Fintype.card (Leaf s c.val)+1,0)) := by
  let G := prunedGraph s.graph
  let b := coreEquiv s hd (.inl o)
  let f (v : CoreVertices s.graph) := if G.Adj b v then
    ({(leafCount (levelParent s hd) v+1,G.degree v-1)} : Multiset (ℕ × ℕ)) else 0
  rw [rows_as_sum]
  change (∑ v, f v) = _
  rw [←(coreEquiv s hd).sum_comp f,Fintype.sum_sum_type]
  have piv (p : Site s) : f (coreEquiv s hd (.inl p)) =
      if (Cuts.trunk (Wing s)).Adj o p then {pivotRow s hd p} else 0 := by
    have eq : G.Adj b (coreEquiv s hd (.inl p)) ↔ (Cuts.trunk (Wing s)).Adj o p := (coreIso s hd).map_adj_iff
    simp [f,eq,G,prunedDegree]
  have trm (c : Cluster s) : f (coreEquiv s hd (.inr c)) =
      if site s c = o then {(Fintype.card (Leaf s c)+1,0)} else 0 := by
    have ha : G.Adj b (coreEquiv s hd (.inr c)) ↔ o = site s c := (coreIso s hd).map_adj_iff
    have eq := ha.trans eq_comm
    simp [f,eq,G,prunedDegree,coreDegree_cluster,cluster_leafCount]
  simp_rw [piv,trm]
  congr 1
  · cases o <;> simp [Fintype.sum_option,Cuts.trunk,nearbyHubs,sum_singletons]
  · rw [←sum_filter, sum_subtype (p := fun c => site s c = o) _ (fun c => by simp),sum_singletons]

/-- A unique bare vertex is canonically one of the actual pivot vertices. -/
theorem sole_site_exists (s : Levels A B C) (hd : s.graph.diam = 6) (hn : bareCount s hd = 1) :
    ∃ o : Site s, bareVertices (leafCount (levelParent s hd)) = {coreEquiv s hd (.inl o)} := by
  rw [bareCount_eq] at hn
  obtain ⟨o,ho⟩ := card_eq_one.mp hn
  refine ⟨o,?_⟩
  ext v
  obtain ⟨p | c,rfl⟩ := (coreEquiv s hd).surjective v
  · have e : BareAt s hd p ↔ p=o := by
      have h : p ∈ univ.filter (BareAt s hd) ↔ p = o := by rw [ho,mem_singleton]
      simpa only [mem_filter,mem_univ,true_and] using h
    simpa only [bareVertices,mem_filter,mem_univ,true_and,mem_singleton,Equiv.apply_eq_iff_eq,Sum.inl.injEq]
      using e
  · simp [bareVertices,(cluster_leafCount_pos s hd c).ne']

private theorem bareAt_sole (s : Levels A B C) (hd : s.graph.diam = 6) (o p : Site s)
    (h : bareVertices (leafCount (levelParent s hd)) = {coreEquiv s hd (.inl o)}) :
    BareAt s hd p ↔ p = o := by
  have e : coreEquiv s hd (.inl p) ∈ bareVertices (leafCount (levelParent s hd)) ↔ p=o := by simp [h]
  simpa only [bareVertices,mem_filter,mem_univ,true_and] using e

theorem sole_bare_vertex_of_site (s : Levels A B C) (hd : s.graph.diam = 6) (hn : bareCount s hd = 1)
    (o : Site s) (ho : BareAt s hd o) :
    bareVertices (leafCount (levelParent s hd)) = {coreEquiv s hd (.inl o)} := by
  obtain ⟨p,hp⟩ := sole_site_exists s hd hn
  rwa [(bareAt_sole s hd p o hp).mp ho]

private theorem pivotRow_pos (s : Levels A B C) (hd : s.graph.diam = 6) (o : Site s) :
    0 < (pivotRow s hd o).2 := Nat.sub_pos_of_lt (coreDegree_pivot s hd o)

private theorem hub_part (s : Levels A B C) (hd : s.graph.diam = 6) (o : Site s) :
    ((neighbourTypes (prunedGraph s.graph) (leafCount (levelParent s hd))
      (coreEquiv s hd (.inl o))).filter (fun r => 0 < r.2)) = nearbyHubs s hd o := by
  rw [pivot_neighbourTypes,Multiset.filter_add,Multiset.filter_map]
  have hz : ((univ : Finset (At s o)).val.filter
      ((fun r : ℕ × ℕ => 0 < r.2) ∘ (fun c : At s o => (Fintype.card (Leaf s c.val)+1,0)))) = 0 :=
    Multiset.filter_eq_nil.mpr (fun _ _ => Nat.lt_irrefl 0)
  rw [hz,Multiset.map_zero,add_zero]
  apply Multiset.filter_eq_self.mpr
  cases o with
  | none =>
    intro r hr
    unfold nearbyHubs at hr
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hr
    exact pivotRow_pos s hd (some i)
  | some i =>
    intro r hr
    obtain rfl : r = pivotRow s hd none := Multiset.mem_singleton.mp hr
    exact pivotRow_pos s hd none

private theorem sole_hubs_match (s : Levels A B C) (t : Levels A' B' C') (hd : s.graph.diam = 6)
    (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph) (o : Site s) (p : Site t)
    (ho : bareVertices (leafCount (levelParent s hd)) = {coreEquiv s hd (.inl o)})
    (hp : bareVertices (leafCount (levelParent t he)) = {coreEquiv t he (.inl p)}) :
    nearbyHubs s hd o = nearbyHubs t he p := by
  rw [←hub_part s hd o,←hub_part t he p,
    sole_neighbourTypes s t hd he hx _ _ ho hp]

/-- At the unique bare site each adjacent terminal contributes its actual
cluster parameter once. This recovers the shallow pool at a bare centre and
the individual wing pool at a bare wing. -/
theorem sole_terminal_parameters (s : Levels A B C) (t : Levels A' B' C') (hd : s.graph.diam = 6)
    (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph) (o : Site s) (p : Site t)
    (ho : bareVertices (leafCount (levelParent s hd)) = {coreEquiv s hd (.inl o)})
    (hp : bareVertices (leafCount (levelParent t he)) = {coreEquiv t he (.inl p)}) :
    univ.val.map (clusterParameter s o) = univ.val.map (clusterParameter t p) := by
  have all := sole_neighbourTypes s t hd he hx _ _ ho hp
  rw [pivot_neighbourTypes,pivot_neighbourTypes,sole_hubs_match s t hd he hx o p ho hp] at all
  have terminals := add_left_cancel all
  have pars := congrArg (Multiset.map (fun r : ℕ × ℕ => r.1-2)) terminals
  simpa only [Multiset.map_map,Function.comp_def,clusterParameter] using pars

private theorem sole_site_iff (s : Levels A B C) (t : Levels A' B' C') (hd : s.graph.diam = 6)
    (he : t.graph.diam = 6) (o : Site s) (p : Site t)
    (hubs : nearbyHubs s hd o = nearbyHubs t he p) : o=none ↔ p=none := by
  have hc := congrArg Multiset.card hubs
  have hs : 2 ≤ Fintype.card (Wing s) := by simpa [Wing,siteCount,DeepWing] using two_deep_of_diameter_six s hd
  have ht : 2 ≤ Fintype.card (Wing t) := by simpa [Wing,siteCount,DeepWing] using two_deep_of_diameter_six t he
  cases o <;> cases p
  · simp
  · simp only [nearbyHubs,Multiset.card_singleton,Multiset.card_map] at hc
    change (univ : Finset (Wing s)).card = 1 at hc
    rw [card_univ] at hc
    omega
  · simp only [nearbyHubs,Multiset.card_singleton,Multiset.card_map] at hc
    change 1 = (univ : Finset (Wing t)).card at hc
    rw [card_univ] at hc
    omega
  · simp

theorem sole_centre_status (s : Levels A B C) (t : Levels A' B' C') (hd : s.graph.diam = 6)
    (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph) (hn : bareCount s hd = 1) :
    BareAt s hd none ↔ BareAt t he none := by
  obtain ⟨o,ho⟩ := sole_site_exists s hd hn
  obtain ⟨p,hp⟩ := sole_site_exists t he ((bareCount_eq_of_ordinaryCSFEq s t hd he hx).symm.trans hn)
  have e := sole_site_iff s t hd he o p (sole_hubs_match s t hd he hx _ _ ho hp)
  rw [bareAt_sole s hd _ _ ho,bareAt_sole t he _ _ hp]
  tauto

theorem sole_leafy_centre_row (s : Levels A B C) (t : Levels A' B' C') (hd : s.graph.diam = 6)
    (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph) (hn : bareCount s hd = 1)
    (hs : ¬ BareAt s hd none) : pivotRow s hd none = pivotRow t he none := by
  obtain ⟨o,ho⟩ := sole_site_exists s hd hn
  obtain ⟨p,hp⟩ := sole_site_exists t he ((bareCount_eq_of_ordinaryCSFEq s t hd he hx).symm.trans hn)
  have hubs := sole_hubs_match s t hd he hx o p ho hp
  have e := sole_site_iff s t hd he o p hubs
  have no : o ≠ none := fun h => hs ((bareAt_sole s hd _ _ ho).mpr h.symm)
  have nt := mt e.mpr no
  cases o <;> cases p <;> simp_all [nearbyHubs]

theorem sole_centre_data (s : Levels A B C) (t : Levels A' B' C') (hd : s.graph.diam = 6)
    (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph) (hn : bareCount s hd = 1) :
    (BareAt s hd none ↔ BareAt t he none) ∧ pivotRow s hd none = pivotRow t he none := by
  have st := sole_centre_status s t hd he hx hn
  refine ⟨st,?_⟩
  by_cases hs : BareAt s hd none
  · obtain ⟨o,ho⟩ := sole_site_exists s hd hn
    obtain ⟨p,hp⟩ := sole_site_exists t he ((bareCount_eq_of_ordinaryCSFEq s t hd he hx).symm.trans hn)
    obtain rfl := ((bareAt_sole s hd _ _ ho).mp hs).symm
    obtain rfl := ((bareAt_sole t he _ _ hp).mp (st.mp hs)).symm
    have tables := (degreeLeaves_of_ordinaryCSFEq s.graph t.graph (levels_is_tree s) (levels_is_tree t)
      (card_gt_two s hd) (card_gt_two t he) hx).2.2
    have d := degree_of_sole (prunedGraph s.graph) (prunedGraph t.graph) (leafCount (levelParent s hd))
      (leafCount (levelParent t he)) _ _ ho hp tables
    rw [prunedDegree,prunedDegree] at d
    have ht := st.mp hs
    change leafCount _ _ = 0 at hs ht
    simp [pivotRow,hs,ht,d]
  · exact sole_leafy_centre_row s t hd he hx hn hs

/-- Centre bareness is recognized for every diameter-six input and every
comparison tree restricted to its actual centre shells. -/
theorem centreBare_iff_of_csf (s : Levels A B C) (t : Levels A' B' C') (hd : s.graph.diam = 6)
    (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph) :
    BareAt s hd none ↔ BareAt t he none := by
  by_cases hm : 2 ≤ bareCount s hd
  · exact bareCentre_of_ordinaryCSFEq s t hd hx hm
  by_cases ho : bareCount s hd = 1
  · exact sole_centre_status s t hd he hx ho
  have hs : bareCount s hd = 0 := by omega
  have ht := (bareCount_eq_of_ordinaryCSFEq s t hd he hx).symm.trans hs
  rw [bareWingCount] at hs ht
  constructor
  · intro h
    simp [h] at hs
  · intro h
    simp [h] at ht

end
end DiameterSix.Geometry
