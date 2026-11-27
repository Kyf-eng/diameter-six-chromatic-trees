import DiameterSix.Spin

/-! # Summing out all pendant leaf colors

For an arbitrary finite core graph and an arbitrary parent map from new
leaves to core vertices, the spin sum on the extended simple graph is exactly
a sum over core colors. No core endpoint is required to have a leaf. -/

noncomputable section
open Classical Finset SimpleGraph
namespace DiameterSix.Graph

variable {U L K F : Type*}

/-- Attach one pendant vertex for each l, with parent p(l). -/
def attachLeaves (T : SimpleGraph U) (p : L → U) : SimpleGraph (U ⊕ L) where
  Adj
    | .inl i, .inl j => T.Adj i j
    | .inl i, .inr l => i = p l
    | .inr l, .inl i => i = p l
    | .inr _, .inr _ => False
  symm := by
    rintro (i|l) (j|k) h
    exacts [h.symm,h,h,h]
  loopless := by
    rintro (i|l)
    exacts [T.loopless i, id]

private def coreEdge : Sym2 U ↪ Sym2 (U ⊕ L) :=
  (⟨Sum.inl, Sum.inl_injective⟩ : U ↪ U ⊕ L).sym2Map

private def leafEdge (p : L → U) : L ↪ Sym2 (U ⊕ L) where
  toFun l := s(Sum.inl (p l),Sum.inr l)
  inj' i j h := by
    have h' : p i = p j ∧ i = j := by simpa [Sym2.eq_iff] using h
    exact h'.2

private theorem attachLeaves_edges [Fintype U] [Fintype L] (T : SimpleGraph U) (p : L → U) :
    (attachLeaves T p).edgeFinset = T.edgeFinset.map coreEdge ∪ univ.map (leafEdge p) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    cases x <;> cases y <;>
      simp [mem_edgeFinset, mem_map, coreEdge, leafEdge, Sym2.exists, Sym2.eq_iff, attachLeaves,
        Function.Embedding.sym2Map_apply]
    · rename_i a b
      constructor
      · intro h; exact ⟨a,b,h,Or.inl ⟨rfl,rfl⟩⟩
      · rintro ⟨_,_,h,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
        exacts [h,h.symm]
    all_goals exact eq_comm

private theorem attachLeaves_disjoint [Fintype U] [Fintype L] (T : SimpleGraph U) (p : L → U) :
    Disjoint (T.edgeFinset.map coreEdge) (univ.map (leafEdge p)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he hl
  obtain ⟨d,_,rfl⟩ := mem_map.mp he
  obtain ⟨l,_,he⟩ := mem_map.mp hl
  induction d using Sym2.ind with
  | _ i j => simp [coreEdge,leafEdge,Sym2.eq_iff,Function.Embedding.sym2Map_apply] at he

/-- Attaching one new leaf per child preserves the tree property for every
parent map, including the map from the empty type. -/
theorem attachLeaves_isTree [Fintype U] [Fintype L] (T : SimpleGraph U) (p : L → U) (ht : T.IsTree) :
    (attachLeaves T p).IsTree := by
  classical
  apply isTree_iff_connected_and_card.mpr
  constructor
  · obtain ⟨r,hr⟩ := (connected_iff_exists_forall_reachable T).mp ht.isConnected
    apply (connected_iff_exists_forall_reachable _).mpr
    let f : T →g attachLeaves T p := ⟨Sum.inl, fun h => h⟩
    refine ⟨Sum.inl r, ?_⟩
    rintro (v|l)
    · exact (hr v).map f
    · have adj : (attachLeaves T p).Adj (Sum.inl (p l)) (Sum.inr l) := rfl
      exact ((hr (p l)).map f).trans adj.reachable
  · rw [Nat.card_eq_fintype_card, ←edgeFinset_card, attachLeaves_edges,
      card_union_of_disjoint (attachLeaves_disjoint T p), card_map, card_map, card_univ,
      Nat.card_eq_fintype_card, Fintype.card_sum]
    have h := ht.card_edgeFinset
    omega

variable [Fintype K] [CommRing F]

private def edgeWeight {V : Type*} (b : K → F) (c : V → K) (e : Sym2 V) : F :=
  1 + if (e.map c).IsDiag then b (c e.out.1) else 0

omit [Fintype K] in
private theorem edgeWeight_pair {V : Type*} (b : K → F) (c : V → K) (u v : V) :
    edgeWeight b c s(u,v) = 1 + if c u = c v then b (c u) else 0 := by
  classical
  have hout := Sym2.out_fst_mem s(u,v)
  rw [Sym2.mem_iff] at hout
  rcases hout with hl | hr
  · simp [edgeWeight,hl]
  · by_cases h : c u = c v <;> simp [edgeWeight,hr,h]

omit [Fintype K] in
private theorem edgeWeight_core (b : K → F) (c : U ⊕ L → K) (e : Sym2 U) :
    edgeWeight b c (coreEdge e) = edgeWeight b (c ∘ Sum.inl) e := by
  induction e using Sym2.ind with
  | _ i j =>
    change edgeWeight b c s(Sum.inl i,Sum.inl j) = _
    simp [edgeWeight_pair]

variable [Fintype U] [Fintype L]

/-- The same edge interactions as the spin model, with independent activity
functions at the individual vertices. -/
def vertexSpinEval {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (A : V → K → F) (b : K → F) : F :=
  ∑ c : V → K, (∏ v, A v (c v)) * ∏ e ∈ G.edgeFinset, edgeWeight b c e

set_option maxHeartbeats 800000 in
/-- Summing colors of newly attached leaves with arbitrary individual activities. -/
theorem vertexSpin_attachLeaves (T : SimpleGraph U) (p : L → U) (A : U ⊕ L → K → F)
    (b : K → F) :
    vertexSpinEval (attachLeaves T p) A b =
    ∑ c : U → K, ((∏ u, A (.inl u) (c u)) * ∏ e ∈ T.edgeFinset,
      (1 + if (e.map c).IsDiag then b (c e.out.1) else 0)) *
      ∏ l, ((∑ k, A (.inr l) k) + A (.inr l) (c (p l)) * b (c (p l))) := by
  classical
  let core := fun c : U → K => (∏ u, A (.inl u) (c u)) * ∏ e ∈ T.edgeFinset, edgeWeight b c e
  let loc := fun (c : U → K) (l : L) (k : K) =>
    A (.inr l) k * (1 + if k = c (p l) then b (c (p l)) else 0)
  let e := Equiv.sumArrowEquivProdArrow U L K
  have each (c : U ⊕ L → K) :
      (∏ v, A v (c v)) * ∏ ed ∈ (attachLeaves T p).edgeFinset, edgeWeight b c ed =
      core (e c).1 * ∏ l, loc (e c).1 l ((e c).2 l) := by
    rw [attachLeaves_edges, prod_union (attachLeaves_disjoint T p), prod_map, prod_map, Fintype.prod_sum_type]
    have hcore (d : Sym2 U) : edgeWeight b c (coreEdge d) = edgeWeight b (e c).1 d :=
      edgeWeight_core b c d
    have hleaf (l : L) : edgeWeight b c (leafEdge p l) =
        1 + if (e c).2 l = (e c).1 (p l) then b ((e c).1 (p l)) else 0 := by
      change edgeWeight b c s(Sum.inl (p l),Sum.inr l) = _
      rw [edgeWeight_pair]
      change 1 + (if c (.inl (p l)) = c (.inr l) then _ else _) =
        1 + (if c (.inr l) = c (.inl (p l)) then _ else _)
      by_cases hh : c (.inl (p l)) = c (.inr l)
      · rw [if_pos hh, if_pos hh.symm]
        rfl
      · rw [if_neg hh, if_neg (Ne.symm hh)]
    simp_rw [hcore, hleaf]
    unfold core loc
    rw [prod_mul_distrib]
    simp only [e, Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd]
    ring
  calc
    _ = ∑ c : U ⊕ L → K, (∏ v, A v (c v)) *
        ∏ ed ∈ (attachLeaves T p).edgeFinset, edgeWeight b c ed := by
      unfold vertexSpinEval
      apply sum_congr
      · ext c; simp
      intro c _
      congr 1
    _ = ∑ c : U ⊕ L → K, core (e c).1 * ∏ l, loc (e c).1 l ((e c).2 l) :=
      sum_congr rfl (fun c _ => each c)
    _ = ∑ cg : (U → K) × (L → K), core cg.1 * ∏ l, loc cg.1 l (cg.2 l) := by
      convert e.sum_comp (fun cg : (U → K) × (L → K) => core cg.1 * ∏ l, loc cg.1 l (cg.2 l)) using 1
    _ = ∑ c : U → K, core c * ∏ l, ∑ k : K, loc c l k := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro c _
      dsimp only
      rw [Fintype.prod_sum, mul_sum]
    _ = _ := by
      unfold loc
      simp_rw [sum_leaf_activity]
      rfl

/-- Exact leaf elimination on a genuine finite simple graph with the
specified leaf-parent map. The remaining edge product is over the core. -/
theorem spin_attachLeaves (T : SimpleGraph U) (p : L → U) (a b : K → F) :
    spinEval (attachLeaves T p) a b =
    ∑ c : U → K, ((∏ u, a (c u)) * ∏ e ∈ T.edgeFinset,
      (1 + if (e.map c).IsDiag then b (c e.out.1) else 0)) *
      ∏ l, ((∑ k, a k) + a (c (p l)) * b (c (p l))) :=
  vertexSpin_attachLeaves T p (fun _ => a) b

/-- The spectral specialization reads the adjacent-leaf counts as powers of
the parent colors. If a core vertex has no attached leaf the exponent is zero. -/
theorem spin_attachLeaves_spectral {E : Type*} [Field E] (T : SimpleGraph U) (p : L → U)
    (a u : K → E) (ha : ∀ i, a i ≠ 0) :
    spinEval (attachLeaves T p) a (fun i => (u i - ∑ k, a k) / a i) =
    ∑ c : U → K, ((∏ v, a (c v)) * ∏ e ∈ T.edgeFinset,
      (1 + if (e.map c).IsDiag then (u (c e.out.1) - ∑ k, a k) / a (c e.out.1) else 0)) *
      ∏ v, u (c v) ^ (univ.filter (fun l => p l = v)).card := by
  classical
  rw [spin_attachLeaves]
  apply sum_congr rfl
  intro c _
  congr 1
  have hsum (v : U) : (∑ k, a k) + a (c v) * ((u (c v) - ∑ k, a k) / a (c v)) = u (c v) := by
    field_simp [ha (c v)]
  simp_rw [hsum]
  have hx := prod_fiberwise_of_maps_to' (s := univ) (t := univ)
    (g := p) (fun i _ => mem_univ _) (fun v => u (c v))
  simpa using hx.symm

section Pruning
variable {V W : Type*} [Fintype V] [Fintype W]
variable (G : SimpleGraph V)

/-- The original leaves are exactly the vertices with a unique adjacent vertex. -/
def originalLeaf (v : V) : Prop := ∃! w, G.Adj v w

private theorem no_adjacent_leaves (hc : G.Connected) (hn : 2 < Fintype.card V)
    {u v : V} (hu : originalLeaf G u) (hv : originalLeaf G v) (ha : G.Adj u v) : False := by
  classical
  have stay {x y : V} (w : G.Walk x y) : x = u ∨ x = v → y = u ∨ y = v := by
    induction w with
    | nil => exact id
    | cons hx _ ih =>
      rintro (rfl|rfl)
      · exact ih (Or.inr (hu.unique hx ha))
      · exact ih (Or.inl (hv.unique hx ha.symm))
  have allIn : (univ : Finset V) ⊆ {u,v} := by
    intro y _
    rcases stay (hc u y).some (Or.inl rfl) with rfl | rfl <;> simp
  have hle := card_le_card allIn
  have hab := card_insert_le u ({v} : Finset V)
  simp only [card_univ,card_singleton] at hle hab
  omega

abbrev OriginalLeaves := {v : V // originalLeaf G v}
abbrev CoreVertices := {v : V // ¬originalLeaf G v}
def prunedGraph : SimpleGraph (CoreVertices G) := G.induce {v | ¬originalLeaf G v}

def originalParent (hc : G.Connected) (hn : 2 < Fintype.card V) (l : OriginalLeaves G) :
    CoreVertices G :=
  ⟨l.property.exists.choose, fun h => no_adjacent_leaves G hc hn l.property h l.property.exists.choose_spec⟩

/-- Recover the actual input graph by attaching its original leaves back
to the induced core. The hypotheses exclude the two-vertex exceptional tree. -/
def pruningIso (hc : G.Connected) (hn : 2 < Fintype.card V) :
    attachLeaves (prunedGraph G) (originalParent G hc hn) ≃g G := by
  classical
  let e := (Equiv.sumComm (CoreVertices G) (OriginalLeaves G)).trans (Equiv.sumCompl (originalLeaf G))
  refine { toEquiv := e, map_rel_iff' := ?_ }
  rintro (v|l) (w|m)
  · rfl
  · change G.Adj v.val m.val ↔ v = originalParent G hc hn m
    constructor
    · intro h
      exact Subtype.ext (m.property.unique h.symm m.property.exists.choose_spec)
    · rintro rfl
      exact m.property.exists.choose_spec.symm
  · change G.Adj l.val w.val ↔ w = originalParent G hc hn l
    constructor
    · intro h
      exact Subtype.ext (l.property.unique h l.property.exists.choose_spec)
    · rintro rfl
      exact l.property.exists.choose_spec
  · change G.Adj l.val m.val ↔ False
    exact ⟨no_adjacent_leaves G hc hn l.property m.property, False.elim⟩

variable {G} {T : SimpleGraph W}

theorem chromaticEval_iso {R : Type*} [CommRing R] (i : G ≃g T) (x : K → R) :
    chromaticEval G x = chromaticEval T x := by
  classical
  let e : (V → K) ≃ (W → K) := Equiv.arrowCongr i.toEquiv (Equiv.refl _)
  let summand := fun c : W → K => if ∀ u v, T.Adj u v → c u ≠ c v then ∏ w, x (c w) else 0
  calc
    _ = ∑ c : V → K, summand (e c) := by
      unfold chromaticEval
      apply sum_congr rfl
      intro c _
      have hc : (∀ u v, G.Adj u v → c u ≠ c v) ↔ ∀ u v, T.Adj u v → (e c) u ≠ (e c) v := by
        constructor
        · intro h u v ha
          exact h (i.symm u) (i.symm v) (i.symm.map_adj_iff.mpr ha)
        · intro h u v ha
          have h' := h (i u) (i v) (i.map_adj_iff.mpr ha)
          change c (i.symm (i u)) ≠ c (i.symm (i v)) at h'
          simpa using h'
      unfold summand
      by_cases hp : ∀ u v, G.Adj u v → c u ≠ c v
      · rw [if_pos hp,if_pos (hc.mp hp)]
        exact (i.symm.toEquiv.prod_comp (fun v => x (c v))).symm
      · rw [if_neg hp,if_neg (fun h => hp (hc.mpr h))]
    _ = _ := e.sum_comp summand

theorem ordinaryCSFEq_of_iso (i : G ≃g T) : OrdinaryCSFEq G T :=
  fun n => chromaticEval_iso i (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℚ)

private theorem attach_original_isTree (hG : G.IsTree) (hn : 2 < Fintype.card V) :
    (attachLeaves (prunedGraph G) (originalParent G hG.isConnected hn)).IsTree := by
  let i := pruningIso G hG.isConnected hn
  exact ⟨i.connected_iff.mpr hG.isConnected,fun _ p hp =>
    hG.IsAcyclic (p.map i.toHom) ((Walk.map_isCycle_iff_of_injective i.injective).mpr hp)⟩

/-- Sum out *all original leaves* of an arbitrary input tree of order at
least three. Both their parents and the core graph come from the input. -/
theorem spin_prune_original {E : Type*} [Field E] [Fintype G.edgeSet] (hG : G.IsTree)
    (hn : 2 < Fintype.card V) (a u : K → E) (ha : ∀ i, a i ≠ 0) :
    spinEval G a (fun i => (u i - ∑ k, a k) / a i) =
    ∑ c : CoreVertices G → K, ((∏ v, a (c v)) * ∏ e ∈ (prunedGraph G).edgeFinset,
      (1 + if (e.map c).IsDiag then (u (c e.out.1) - ∑ k, a k) / a (c e.out.1) else 0)) *
      ∏ v, u (c v) ^ (univ.filter (fun l => originalParent G hG.isConnected hn l = v)).card := by
  classical
  let i := pruningIso G hG.isConnected hn
  have hh := spinEval_eq_of_ordinaryCSFEq (attach_original_isTree hG hn) hG
    (ordinaryCSFEq_of_iso i) a (fun i => (u i - ∑ k, a k) / a i)
  rw [← hh]
  convert spin_attachLeaves_spectral (prunedGraph G) (originalParent G hG.isConnected hn) a u ha using 1
  apply sum_congr
  · ext c; simp
  · intro c _
    congr!

end Pruning
end DiameterSix.Graph
