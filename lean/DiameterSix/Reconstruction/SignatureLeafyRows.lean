import DiameterSix.Reconstruction.SignatureLeafy

/-! Read the remaining type and pool inputs of the three-colour centre
recovery from the two unrooted joint histograms. -/

namespace DiameterSix.LeafySource
open Classical Finset SimpleGraph Assembly LevelsSteiner LevelsMarkings Geometry BareComparison
open Graph ThreeSpin
noncomputable section

private theorem sum_singletons {I D : Type*} (s : Finset I) (f : I → D) :
    ∑ i ∈ s, ({f i} : Multiset D) = s.val.map f := by
  simpa only [Finset.sum, Multiset.map_map,Function.comp_def] using
    Multiset.sum_map_singleton (s.val.map f)

private theorem poolSum {I L : Type*} [Fintype I] [Fintype L] (p : L → Unit ⊕ I) (q : L → ℕ) :
    ∑ v, terminalPool p q v = univ.val.map q := by
  have h := sum_fiberwise_of_maps_to (s := (univ : Finset L)) (t := (univ : Finset (Unit ⊕ I)))
    (g := p) (fun _ _ => mem_univ _) (fun l => ({q l} : Multiset ℕ))
  simpa [sum_singletons,terminalPool] using h

private theorem all_orders {I J L E : Type*} [Fintype I] [Fintype J] [Fintype L] [Fintype E]
    (M : LeafyModel I J L E) :
    M.centralPool + M.bare.sum + Centre.pools M.leafy = univ.val.map M.orders := by
  have h := poolSum M.parent M.orders
  simp only [Fintype.sum_sum_type,Fintype.sum_unique] at h
  simpa only [LeafyModel.centralPool, LeafyModel.bare, LeafyModel.leafy, Centre.pools,
    Multiset.map_map, Function.comp_def, Finset.sum, add_assoc] using h

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable (s : Levels A B C) (hd : s.graph.diam = 6)

theorem orders_eq_geometric :
    univ.val.map (order s hd) = (centralPool s + (deepPools s).sum).map (· + 2) := by
  rw [totalPool_eq_clusters,Multiset.map_map]
  apply congrArg (fun f : Cluster s → ℕ => univ.val.map f)
  funext c
  have h : 0 < Fintype.card (Leaf s c) := by
    obtain ⟨v,hv,he⟩ := c.property
    exact Fintype.card_pos_iff.mpr ⟨⟨v,hv,he⟩⟩
  change order s hd c = Fintype.card (Leaf s c) - 1 + 2
  rw [order_eq]
  omega

private theorem attach_degree {I L : Type*} [Fintype I] [Fintype L] (G : SimpleGraph I)
    (p : L → I) (v : I) :
    (attachLeaves G p).degree (.inl v) = G.degree v + (univ.filter (fun l => p l = v)).card := by
  have eq : (attachLeaves G p).neighborFinset (.inl v) =
      (G.neighborFinset v).disjSum (univ.filter (fun l => p l = v)) := by
    ext w
    cases w <;> simp [attachLeaves,eq_comm]
  rw [←card_neighborFinset_eq_degree,eq,card_disjSum,card_neighborFinset_eq_degree]

private theorem attached_leaf_degree {I L : Type*} [Fintype I] [Fintype L] (G : SimpleGraph I)
    (p : L → I) (l : L) : (attachLeaves G p).degree (.inr l) = 1 := by
  rw [←card_neighborFinset_eq_degree,card_eq_one]
  refine ⟨.inl (p l),?_⟩
  ext w
  cases w <;> simp [attachLeaves]

private theorem cluster_card {I L : Type*} [Fintype L] (p : L → Unit ⊕ I)
    (q : L → ℕ) (v : Unit ⊕ I) :
    (terminalPool p q v).card = (univ.filter (fun l => p l = v)).card := by
  rw [terminalPool,Multiset.card_map]
  rfl

private abbrev OldVertex := ThreeSpin.CoreVertices (BareIndex s hd) (LeafyIndex s hd) (Cluster s)

private def presentCoreIso :
    attachLeaves (centralStar (BareIndex s hd ⊕ LeafyIndex s hd)) (clusterParent s hd) ≃g
      prunedGraph s.graph := (numberedCore s hd).trans (coreIso s hd)

private def pRow (v : OldVertex s hd) :=
  (((prunedGraph s.graph).degree (presentCoreIso s hd v)) - 1,
    CoreTypesGraph.leafCount (levelParent s hd) (presentCoreIso s hd v) + 1)

private theorem row_snd (v : OldVertex s hd) : (pRow s hd v).2 = ThreeSpin.leafCount (leafParent s hd) v + 1 := by
  rw [count_leafParent,countAt_eq_original]
  rfl

private theorem row_fst (v : OldVertex s hd) :
    (pRow s hd v).1 =
      (attachLeaves (centralStar (BareIndex s hd ⊕ LeafyIndex s hd)) (clusterParent s hd)).degree v - 1 := by
  apply congrArg (· - 1)
  have e := (Fintype.card_congr ((presentCoreIso s hd).mapNeighborSet v)).symm
  simpa only [card_neighborSet_eq_degree] using e

private theorem attach_degree_pool {I L : Type*} [Fintype I] [Fintype L]
    (G : SimpleGraph (Unit ⊕ I)) (p : L → Unit ⊕ I) (q : L → ℕ) (v : Unit ⊕ I) :
    (attachLeaves G p).degree (.inl v) = G.degree v + (terminalPool p q v).card := by
  rw [attach_degree,cluster_card]
  apply congrArg (G.degree v + ·)
  apply congrArg Finset.card
  ext l
  simp

private theorem star_center_degree (I : Type*) [Fintype I] :
    (centralStar I).degree (.inl ()) = Fintype.card I := by
  rw [centralStar,attach_degree]
  simp
  rw [degree_eq_zero_iff_not_mem_support]
  rintro ⟨w,hw⟩
  exact hw

private theorem row_center (hc : 0 < countAt s hd (.inl none)) :
    pRow s hd (.inl (.inl ())) =
      ((actualModel s hd hc).centerExcess,(actualModel s hd hc).centerWeight) := by
  apply Prod.ext
  · rw [row_fst, attach_degree_pool _ _ (order s hd),star_center_degree,Fintype.card_sum]
    change _ = (terminalPool (clusterParent s hd) (order s hd) (.inl ())).card +
      Fintype.card (BareIndex s hd) + Fintype.card (LeafyIndex s hd) - 1
    omega
  · rw [row_snd,center_count]
    rfl

private theorem row_leafy (hc : 0 < countAt s hd (.inl none)) (j : LeafyIndex s hd) :
    pRow s hd (.inl (.inr (.inr j))) =
      ((terminalPool (clusterParent s hd) (order s hd) (.inr (.inr j))).card,
        (actualModel s hd hc).weights j) := by
  apply Prod.ext
  · rw [row_fst,attach_degree_pool _ _ (order s hd),centralStar,attached_leaf_degree]
    omega
  · rw [row_snd,leafy_count]
    rfl

/-- Positive excess and weight above one select the leafy centre and leafy
wing roots. Rows are returned in weight, excess order. -/
def leafyRow (r : ℕ × ℕ) : Multiset (ℕ × ℕ) :=
  if 0 < r.1 ∧ 1 < r.2 then {(r.2,r.1)} else 0

theorem leafy_types_from_joint (hc : 0 < countAt s hd (.inl none)) :
    ((CoreTypesGraph.jointTypes s.graph (levels_is_tree s) (card_gt_two s hd)).map leafyRow).sum =
      ((actualModel s hd hc).centerWeight,(actualModel s hd hc).centerExcess) ::ₘ
        Centre.rootTypes (actualModel s hd hc).leafy := by
  let row (v : Graph.CoreVertices s.graph) :=
    ((prunedGraph s.graph).degree v - 1, CoreTypesGraph.leafCount (levelParent s hd) v + 1)
  have h : ((CoreTypesGraph.jointTypes s.graph (levels_is_tree s) (card_gt_two s hd)).map leafyRow).sum =
      ∑ v : Graph.CoreVertices s.graph, leafyRow (row v) := by
    simp only [CoreTypesGraph.jointTypes,CoreTypesGraph.degreeLeaves,Finset.sum,
      Multiset.map_map,Function.comp_def,row,levelParent]
  rw [h,←(presentCoreIso s hd).toEquiv.sum_comp (fun v => leafyRow (row v))]
  change ∑ v : OldVertex s hd, leafyRow (pRow s hd v) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique]
  have hp (v : Site s) :
      0 < (prunedGraph s.graph).degree (coreEquiv s hd (.inl v)) - 1 := by
    rw [prunedDegree]
    have := coreDegree_pivot s hd v
    omega
  have cpos : 0 < (actualModel s hd hc).centerExcess := by
    have e : (pRow s hd (.inl (.inl ()))).1 = (actualModel s hd hc).centerExcess :=
      congrArg Prod.fst (row_center s hd hc)
    exact e ▸ (show 0 < (pRow s hd (.inl (.inl ()))).1 from hp none)
  have haz (i : BareIndex s hd) : leafyRow (pRow s hd (.inl (.inr (.inl i)))) = 0 := by
    unfold leafyRow
    rw [row_snd,bare_count]
    simp
  have hterm (c : Cluster s) : leafyRow (pRow s hd (.inr c)) = 0 := by
    unfold leafyRow
    rw [row_fst,attached_leaf_degree]
    simp
  have hleaf (j : LeafyIndex s hd) : leafyRow (pRow s hd (.inl (.inr (.inr j)))) =
      {((actualModel s hd hc).weights j,(terminalPool (clusterParent s hd) (order s hd) (.inr (.inr j))).card)} := by
    have hj : 0 < (pRow s hd (.inl (.inr (.inr j)))).1 := hp (some j.val)
    rw [row_leafy s hd hc] at hj ⊢
    have hj' : 1 < (actualModel s hd hc).weights j := by
      change 1 < countAt s hd (.inl (some j.val)) + 1
      have := j.property
      omega
    simp [leafyRow,hj,hj']
  have hc' : 1 < (actualModel s hd hc).centerWeight := by
    change 1 < countAt s hd (.inl none) + 1
    omega
  have cent : leafyRow (pRow s hd (.inl (.inl default))) =
      {((actualModel s hd hc).centerWeight,(actualModel s hd hc).centerExcess)} := by
    change leafyRow (pRow s hd (.inl (.inl ()))) = _
    rw [row_center s hd hc]
    exact if_pos ⟨cpos,hc'⟩
  simp only [haz,hterm,hleaf,cent,sum_const_zero,zero_add,add_zero,sum_singletons,Centre.rootTypes,
    LeafyModel.leafy,Multiset.map_map,Function.comp_def,Multiset.singleton_add]
  rfl

private theorem bounded_pool (H : Multiset ℕ) (q : ℕ) (h : q ∈ H) : q ≤ H.sum := by
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem h
  simp

private theorem model_bare_pos {I J L E : Type*} [Fintype I] [Fintype J] [Fintype L] [Fintype E]
    (M : LeafyModel I J L E) (W : Multiset ℕ) (h : W ∈ M.bare) : 0 < W.card := by
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
  exact M.nonemptyBare i

theorem site_orders (k : Unit ⊕ (BareIndex s hd ⊕ LeafyIndex s hd)) :
    terminalPool (clusterParent s hd) (order s hd) k =
      (univ.val.map (clusterParameter s (siteEquiv s hd k))).map (· + 2) := by
  let o := siteEquiv s hd k
  have hf : terminalPool (clusterParent s hd) (order s hd) k =
      (univ.filter (fun c : Cluster s => site s c = o)).val.map (order s hd) := by
    unfold terminalPool
    apply congrArg (fun H : Finset (Cluster s) => H.val.map (order s hd))
    ext c
    simp only [mem_filter,mem_univ,true_and]
    exact (siteEquiv s hd).symm_apply_eq
  rw [hf,←univ_val_map_subtype_val,Multiset.map_map,Multiset.map_map]
  apply congrArg (fun f : At s o → ℕ => univ.val.map f)
  funext c
  change order s hd c.val = Fintype.card (Leaf s c.val) - 1 + 2
  rw [order_eq]
  obtain ⟨v,hv,he⟩ := c.val.property
  have hp : 0 < Fintype.card (Leaf s c.val) := Fintype.card_pos_iff.mpr ⟨⟨v,hv,he⟩⟩
  omega

theorem model_central_orders (hc : 0 < countAt s hd (.inl none)) :
    (actualModel s hd hc).centralPool = (centralPool s).map (· + 2) := site_orders s hd (.inl ())

variable {A' B' C' : Type*} [Fintype A'] [Fintype B'] [Fintype C']

theorem leafyResidual_of_known_bare (t : Levels A' B' C') (he : t.graph.diam = 6)
    (hs : 0 < countAt s hd (.inl none)) (ht : 0 < countAt t he (.inl none))
    (hx : OrdinaryCSFEq s.graph t.graph)
    (bare : (actualModel s hd hs).bare = (actualModel t he ht).bare) :
    (actualModel s hd hs).centralPool + Centre.pools (actualModel s hd hs).leafy =
      (actualModel t he ht).centralPool + Centre.pools (actualModel t he ht).leafy := by
  let M := actualModel s hd hs
  let N := actualModel t he ht
  have a := (all_orders M).trans ((orders_eq_geometric s hd).trans
    ((congrArg (Multiset.map (· + 2)) (totalPool_of_ordinaryCSFEq s t hd hx)).trans
    ((orders_eq_geometric t he).symm.trans (all_orders N).symm)))
  have eqB : M.bare = N.bare := bare
  rw [eqB] at a
  exact add_right_cancel ((add_right_comm M.centralPool (Centre.pools M.leafy) N.bare.sum).trans
    (a.trans (add_right_comm N.centralPool N.bare.sum (Centre.pools N.leafy))))

/-- Knowing the bare wing pools on two leafy-centre trees suffices to recover
both actual centre coordinates and its complete cluster pool. Joint types,
the residual total pool, the largest bare wing and an admissible even
specialization are all obtained inside this result. -/
theorem center_of_known_bare (t : Levels A' B' C') (he : t.graph.diam = 6)
    (hs : 0 < countAt s hd (.inl none)) (ht : 0 < countAt t he (.inl none))
    (hx : OrdinaryCSFEq s.graph t.graph)
    (nonempty : (actualModel s hd hs).bare ≠ 0)
    (bare : (actualModel s hd hs).bare = (actualModel t he ht).bare) :
    (actualModel s hd hs).centerWeight = (actualModel t he ht).centerWeight ∧
    (actualModel s hd hs).centerExcess = (actualModel t he ht).centerExcess ∧
    centralPool s = centralPool t := by
  let M := actualModel s hd hs
  let N := actualModel t he ht
  have total := leafyResidual_of_known_bare s hd t he hs ht hx bare
  have types : (M.centerWeight,M.centerExcess) ::ₘ Centre.rootTypes M.leafy =
      (N.centerWeight,N.centerExcess) ::ₘ Centre.rootTypes N.leafy := by
    rw [←leafy_types_from_joint s hd hs,←leafy_types_from_joint t he ht]
    rw [CoreTypesGraph.jointTypes_of_ordinaryCSFEq s.graph t.graph (levels_is_tree s) (levels_is_tree t)
      (card_gt_two s hd) (card_gt_two t he) hx]
  let cards := (M.bare.map Multiset.card).toFinset
  obtain ⟨W,hW⟩ := Multiset.exists_mem_of_ne_zero nonempty
  have hmem (U : Multiset ℕ) (h : U ∈ M.bare) : U.card ∈ cards :=
    Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨U,h,rfl⟩)
  have ne : cards.Nonempty := ⟨W.card,hmem W hW⟩
  let d := cards.max' ne
  obtain ⟨W',hW',hd'⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp (cards.max'_mem ne))
  have positive : 0 < d := lt_of_lt_of_eq (model_bare_pos M W' hW') hd'
  let n := M.centralPool.card + N.centralPool.card + M.centralPool.sum + N.centralPool.sum
  let y := 2*(n+2)
  have eq := LeafyModel.recover_center_of_ordinaryCSFEq M N (n := n) (y := y) (d := d)
    (by dsimp [y]; omega) positive (dvd_mul_right _ _) (by dsimp [y];omega)
    (fun k => ((ordinaryCSFEq_of_iso (presentedIso s hd)) k).trans
      ((hx k).trans ((ordinaryCSFEq_of_iso (presentedIso t he)) k).symm))
    bare ⟨W',hW',hd'⟩ (fun U h => ⟨model_bare_pos M U h,le_max' cards U.card (hmem U h)⟩)
    (by dsimp [n];omega) (by dsimp [n];omega)
    (fun q h => by have := bounded_pool M.centralPool q h; dsimp [n];omega)
    (fun q h => by have := bounded_pool N.centralPool q h; dsimp [n];omega)
    total types
  refine ⟨eq.1,eq.2.1,?_⟩
  have hp := (model_central_orders s hd hs).symm.trans
    (eq.2.2.trans (model_central_orders t he ht))
  exact Multiset.map_injective (fun _ _ e => Nat.add_right_cancel e) hp

end
end DiameterSix.LeafySource
