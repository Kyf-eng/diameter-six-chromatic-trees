import DiameterSix.Reconstruction.GeometryMixed
import DiameterSix.StarGrade

/-! Detecting a bare centre adjacent to a bare deep-wing root from an
ordinary star-table coefficient. This test permits leafy and bare wings
together, and does not assume the position of any bare vertex. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph Polynomial Graph Assembly LevelsSteiner LevelsMarkings
open CoreTypesGraph CoreStarDegree CoreStarCuts
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

abbrev BareAt (s : Levels A B C) (hd : s.graph.diam = 6) (o : Site s) :=
  leafCount (levelParent s hd) (coreEquiv s hd (.inl o)) = 0

/-- The central vertex is bare and at least one of its actual deep wings is bare. -/
def CentralBareEdge (s : Levels A B C) (hd : s.graph.diam = 6) : Prop :=
  BareAt s hd none ∧ ∃ i : Wing s, BareAt s hd (some i)

theorem cluster_leafCount_pos (s : Levels A B C) (hd : s.graph.diam = 6) (c : Cluster s) :
    0 < leafCount (levelParent s hd) (coreEquiv s hd (.inr c)) := by
  rw [cluster_leafCount]
  obtain ⟨v,hv⟩ := c.property
  exact Fintype.card_pos_iff.mpr ⟨⟨v,hv⟩⟩

private theorem bare_at_pivot (s : Levels A B C) (hd : s.graph.diam = 6) (u : CoreVertices s.graph)
    (h : leafCount (levelParent s hd) u = 0) : ∃ o, u = coreEquiv s hd (.inl o) := by
  obtain ⟨o | c,rfl⟩ := (coreEquiv s hd).surjective u
  · exact ⟨o,rfl⟩
  · have := cluster_leafCount_pos s hd c
    omega

private theorem bare_has_neighbour (s : Levels A B C) (hd : s.graph.diam = 6) (u : CoreVertices s.graph)
    (h : StarGrade.leafCount (levelParent s hd) u = 0) : ∃ v, (prunedGraph s.graph).Adj u v := by
  obtain ⟨o,rfl⟩ := bare_at_pivot s hd u h
  apply ((prunedGraph s.graph).degree_pos_iff_exists_adj _).mp
  rw [prunedDegree]
  exact zero_lt_one.trans (coreDegree_pivot s hd o)

private theorem pivots_adj (s : Levels A B C) (hd : s.graph.diam = 6) (o p : Site s) :
    (prunedGraph s.graph).Adj (coreEquiv s hd (.inl o)) (coreEquiv s hd (.inl p)) ↔
      o = none ∧ p ≠ none ∨ p = none ∧ o ≠ none := (coreIso s hd).map_adj_iff

private theorem centralEdge_of_left {s : Levels A B C} {hd : s.graph.diam = 6} {o p : Site s}
    (ho : BareAt s hd o) (hp : BareAt s hd p) (h : o = none ∧ p ≠ none) :
    CentralBareEdge s hd := by
  obtain ⟨rfl,hn⟩ := h
  cases p with
  | none => exact (hn rfl).elim
  | some i => exact ⟨ho,i,hp⟩

/-- All bare--bare edges of the actual pruned graph are central trunk
edges. In particular this identifies the previously unknown centre type. -/
theorem centralBareEdge_iff (s : Levels A B C) (hd : s.graph.diam = 6) :
    CentralBareEdge s hd ↔ ∃ u v : CoreVertices s.graph, (prunedGraph s.graph).Adj u v ∧
      leafCount (levelParent s hd) u = 0 ∧ leafCount (levelParent s hd) v = 0 := by
  constructor
  · rintro ⟨ho,i,hi⟩
    exact ⟨_,_,(pivots_adj s hd none (some i)).mpr (.inl ⟨rfl,by simp⟩),ho,hi⟩
  · rintro ⟨u,v,ha,hu,hv⟩
    obtain ⟨o,rfl⟩ := bare_at_pivot s hd u hu
    obtain ⟨p,rfl⟩ := bare_at_pivot s hd v hv
    exact ((pivots_adj s hd o p).mp ha).elim (centralEdge_of_left hu hv) (centralEdge_of_left hv hu)

def markedCount (s : Levels A B C) (hd : s.graph.diam = 6) : ℕ :=
  (marked (StarGrade.leafCount (levelParent s hd))).card

def gradeSlice (s : Levels A B C) (hd : s.graph.diam = 6) : Polynomial ℚ :=
  coreSum (prunedGraph s.graph) (levelParent s hd) (starBlock (StarGrade.graded 0 (fun _ => 1)))

/-- At the all-ones nonsingleton specialization the coefficient one
above the positive-weight count tests for adjacency of bare vertices. -/
theorem centralBareEdge_iff_coeff_pos (s : Levels A B C) (hd : s.graph.diam = 6) :
    CentralBareEdge s hd ↔ 0 < (gradeSlice s hd).coeff (markedCount s hd + 1) := by
  constructor
  · rintro ⟨hroot,i,hi⟩
    let e := coreEquiv s hd
    let z := e (.inl none)
    let v := e (.inl (some i))
    apply (StarGrade.bare_edge_degree (prunedGraph s.graph) (levelParent s hd) z v
      ((pivots_adj s hd (some i) none).mpr (.inr ⟨rfl,by simp⟩)) hroot hi ?_ ?_).2
    · intro u w hadj hu hw
      obtain ⟨a,rfl⟩ := bare_at_pivot s hd u hu
      obtain ⟨b,rfl⟩ := bare_at_pivot s hd w hw
      rcases (pivots_adj s hd a b).mp hadj with h | h
      · exact Or.inl (congrArg (fun o : Site s => e (.inl o)) h.1)
      · exact Or.inr (congrArg (fun o : Site s => e (.inl o)) h.1)
    · intro u hu hne _
      obtain ⟨o,rfl⟩ := bare_at_pivot s hd u hu
      cases o with
      | none => exact (hne rfl).elim
      | some j =>
        obtain ⟨c,hc⟩ := cluster_at_wing s j
        exact ⟨e (.inr c), (coreIso s hd).map_adj_iff.mpr hc.symm,cluster_leafCount_pos s hd c⟩
  · intro h
    by_contra hn
    have noedge := (centralBareEdge_iff s hd).not.mp hn
    have bound := (StarGrade.no_bare_edge_degree (prunedGraph s.graph) (levelParent s hd)
      (bare_has_neighbour s hd) (fun u v ha hu hv => noedge ⟨u,v,ha,hu,hv⟩)).1 0 (fun _ => 1)
    have zero := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le bound)
    exact h.ne' zero

private theorem readoff_marked (s : Levels A B C) (hd : s.graph.diam = 6) :
    ((jointTypes s.graph (levels_is_tree s) (card_gt_two s hd)).filter (fun r => 1 < r.2)).card =
      markedCount s hd := by
  simp only [jointTypes,degreeLeaves,Multiset.filter_map,Multiset.card_map,Function.comp_apply,
    markedCount,marked,← Finset.card_def]
  congr 1
  ext v
  simp [Function.comp_def,levelParent,CoreTypesGraph.leafCount,StarGrade.leafCount]

variable {A' B' C' : Type*} [Fintype A'] [Fintype B'] [Fintype C']

/-- The positive-weight count itself is part of the joint degree/weight table. -/
theorem markedCount_eq_of_ordinaryCSFEq (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph) :
    markedCount s hd = markedCount t he := by
  have eq := jointTypes_of_ordinaryCSFEq s.graph t.graph (levels_is_tree s) (levels_is_tree t)
    (card_gt_two s hd) (card_gt_two t he) hx
  rw [←readoff_marked s hd, ←readoff_marked t he,eq]

/-- Equality of ordinary inputs forces equality of the actual bare-edge test
on two diameter-six level graphs. The second diameter follows from the first. -/
theorem centralBareEdge_of_ordinaryCSFEq (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph) :
    CentralBareEdge s hd ↔ CentralBareEdge t
      ((diam_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree t) hx).symm.trans hd) := by
  let he := (diam_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree t) hx).symm.trans hd
  have hp := pruned_starPolynomial_eq_of_ordinaryCSFEq s.graph t.graph
    (levels_is_tree s) (levels_is_tree t) (card_gt_two s hd) (card_gt_two t he) hx
  let ev : MvPolynomial ℕ ℚ →+* Polynomial ℚ :=
    MvPolynomial.eval₂Hom Polynomial.C (StarGrade.graded 0 (fun _ => 1))
  have eq : gradeSlice s hd = gradeSlice t he := by
    simpa only [gradeSlice,coreSum,blocks,starBlock,map_sum,map_prod,map_mul,map_pow,map_neg,
      map_natCast,ev,MvPolynomial.eval₂Hom_X'] using congrArg ev hp
  rw [centralBareEdge_iff_coeff_pos s hd,centralBareEdge_iff_coeff_pos t he,eq,
    markedCount_eq_of_ordinaryCSFEq s t hd he hx]

/-- The count of all bare vertices, read with multiplicity from joint types. -/
def bareCount (s : Levels A B C) (hd : s.graph.diam = 6) :=
  ((jointTypes s.graph (levels_is_tree s) (card_gt_two s hd)).filter (fun r => r.2=1)).card

theorem bareCount_eq (s : Levels A B C) (hd : s.graph.diam = 6) :
    bareCount s hd = (univ.filter (BareAt s hd)).card := by
  let p := levelParent s hd
  have h : bareCount s hd = ∑ u, (if leafCount p u = 0 then 1 else 0) := by
    rw [bareCount,jointTypes,degreeLeaves,Multiset.filter_map,Multiset.filter_map,
      Multiset.card_map,Multiset.card_map]
    change (univ.filter _).card = _
    rw [card_filter]
    simp [Function.comp_def,p,levelParent]
  rw [h, ← (coreEquiv s hd).sum_comp (fun u => if leafCount p u = 0 then 1 else 0),
    Fintype.sum_sum_type,card_filter]
  have hz (c : Cluster s) : leafCount p (coreEquiv s hd (.inr c)) ≠ 0 :=
    (cluster_leafCount_pos s hd c).ne'
  simp only [hz,if_false,sum_const_zero,add_zero]
  rfl

/-- The zero bare-count branch is exactly the case of a proper tree. -/
theorem allLeafy_iff_bareCount_zero (s : Levels A B C) (hd : s.graph.diam = 6) :
    AllLeafy s.graph ↔ bareCount s hd = 0 := by
  rw [bareCount_eq,card_eq_zero,eq_empty_iff_forall_not_mem]
  constructor
  · intro h o ho
    let u := coreEquiv s hd (.inl o)
    have hp := (leafCount_pos s.graph (levels_is_tree s).isConnected (card_gt_two s hd) u).mpr
      (h u.val u.property)
    have hz := (mem_filter.mp ho).2
    exact hp.ne' hz
  · intro h v hv
    let u : CoreVertices s.graph := ⟨v,hv⟩
    apply (leafCount_pos s.graph (levels_is_tree s).isConnected (card_gt_two s hd) u).mp
    apply Nat.pos_of_ne_zero
    intro hz
    obtain ⟨o,hu⟩ := bare_at_pivot s hd u hz
    apply h o (mem_filter.mpr ⟨mem_univ _,?_⟩)
    change leafCount (levelParent s hd) (coreEquiv s hd (.inl o)) = 0
    rwa [←hu]

theorem bareCount_eq_of_ordinaryCSFEq (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph) :
    bareCount s hd = bareCount t he := by
  unfold bareCount
  rw [jointTypes_of_ordinaryCSFEq s.graph t.graph (levels_is_tree s) (levels_is_tree t)
    (card_gt_two s hd) (card_gt_two t he) hx]

/-- With at least two bare vertices, a bare centre necessarily touches
another bare vertex. -/
theorem bareCentre_iff_centralBareEdge (s : Levels A B C) (hd : s.graph.diam = 6)
    (hcount : 2 ≤ bareCount s hd) : BareAt s hd none ↔ CentralBareEdge s hd := by
  refine ⟨fun hr => ⟨hr,?_⟩, fun h => h.1⟩
  by_contra no
  have sub : univ.filter (BareAt s hd) ⊆ {none} := by
    intro o ho
    cases o with
    | none => simp
    | some i => exact (no ⟨i,(mem_filter.mp ho).2⟩).elim
  have hc := Finset.card_le_card sub
  rw [Finset.card_singleton] at hc
  rw [bareCount_eq] at hcount
  omega

/-- Mixed trees with at least two bare vertices agree on whether their
actual geometric centres carry a direct original leaf. -/
theorem bareCentre_of_ordinaryCSFEq (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph) (hcount : 2 ≤ bareCount s hd) :
    BareAt s hd none ↔ BareAt t
      ((diam_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree t) hx).symm.trans hd) none := by
  let he := (diam_eq_of_ordinaryCSFEq (levels_is_tree s) (levels_is_tree t) hx).symm.trans hd
  have hn := bareCount_eq_of_ordinaryCSFEq s t hd he hx
  exact (bareCentre_iff_centralBareEdge s hd hcount).trans
    ((centralBareEdge_of_ordinaryCSFEq s t hd hx).trans
      (bareCentre_iff_centralBareEdge t he (hn ▸ hcount)).symm)

end
end DiameterSix.Geometry
