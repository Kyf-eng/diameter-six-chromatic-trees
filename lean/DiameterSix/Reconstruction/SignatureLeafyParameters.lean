import DiameterSix.Reconstruction.SignatureMixed
import DiameterSix.Reconstruction.SignatureLeafyRows

/-! Express every part of the geometric shell signature in the indexing
of the three-colour observable. -/

namespace DiameterSix.LeafySource
open Classical Finset SimpleGraph Assembly LevelsSteiner LevelsMarkings Geometry BareComparison
open Graph ThreeSpin
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable (s : Levels A B C) (hd : s.graph.diam = 6)

private def centerLeafEquiv : CenterLeaf s ≃
    {l : OriginalLeaves s.graph // levelParent s hd l = coreEquiv s hd (.inl none)} := by
  let f (a : CenterLeaf s) := (⟨⟨V₁ a.val,(leaf_first s a.val).mpr a.property⟩, by
    apply Subtype.ext
    exact ((leaf_first s a.val).mpr a.property).unique
      ((leaf_first s a.val).mpr a.property).exists.choose_spec (Or.inl rfl)⟩ :
    {l : OriginalLeaves s.graph // levelParent s hd l = coreEquiv s hd (.inl none)})
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b e
    exact Subtype.ext (Sum.inl.inj (Sum.inr.inj (congrArg (fun z => z.val.val) e)))
  · rintro ⟨l,hl⟩
    have h := l.property.exists.choose_spec
    change s.graph.Adj l.val (levelParent s hd l).val at h
    rw [hl] at h
    obtain ⟨a,ha⟩ := (adj_root s l.val).mp h.symm
    refine ⟨⟨a,(leaf_first s a).mp (ha ▸ l.property)⟩,Subtype.ext (Subtype.ext ha.symm)⟩

private def wingLeafEquiv (i : Wing s) : WingLeaf s (wing s i).val ≃
    {l : OriginalLeaves s.graph // levelParent s hd l = coreEquiv s hd (.inl (some i))} := by
  let f (b : WingLeaf s (wing s i).val) := (⟨⟨V₂ b.val,(leaf_second s b.val).mpr b.property.2⟩,by
    apply Subtype.ext
    apply ((leaf_second s b.val).mpr b.property.2).unique
      ((leaf_second s b.val).mpr b.property.2).exists.choose_spec
    exact ((adj_first s _ _).mpr (.inr ⟨b.val,b.property.1,rfl⟩)).symm⟩ :
    {l : OriginalLeaves s.graph // levelParent s hd l = coreEquiv s hd (.inl (some i))})
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro b c e
    exact Subtype.ext (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (congrArg (fun z => z.val.val) e))))
  · rintro ⟨l,hl⟩
    have h := l.property.exists.choose_spec
    change s.graph.Adj l.val (levelParent s hd l).val at h
    rw [hl] at h
    obtain hroot | ⟨b,hb,hv⟩ := (adj_first s _ l.val).mp h.symm
    · exact False.elim (root_not_leaf s hd (hroot ▸ l.property))
    · refine ⟨⟨b,hb,(leaf_second s b).mp (hv ▸ l.property)⟩,Subtype.ext (Subtype.ext hv.symm)⟩

theorem center_leafCount : countAt s hd (.inl none) = Fintype.card (CenterLeaf s) := by
  rw [countAt_eq_original,Fintype.card_congr (centerLeafEquiv s hd),Fintype.card_subtype,
    CoreTypesGraph.leafCount]
  apply congrArg Finset.card
  ext l
  simp

theorem wing_leafCount (i : Wing s) :
    countAt s hd (.inl (some i)) = Fintype.card (WingLeaf s (wing s i).val) := by
  rw [countAt_eq_original,Fintype.card_congr (wingLeafEquiv s hd i),Fintype.card_subtype,
    CoreTypesGraph.leafCount]
  apply congrArg Finset.card
  ext l
  simp

def bareEquiv : BareIndex s hd ≃ BareWing s :=
  (Fintype.equivFin (DeepWing s)).symm.subtypeEquiv (fun i => by
    rw [wing_leafCount s hd i]
    change _ = 0 ↔ ¬0 < Fintype.card (WingLeaf s (wing s i).val)
    omega)

def leafyEquiv : LeafyIndex s hd ≃ LeafyWing s :=
  (Fintype.equivFin (DeepWing s)).symm.subtypeEquiv (fun i => by
    rw [wing_leafCount s hd i]; exact Nat.pos_iff_ne_zero.symm)

theorem wing_orders (k : BareIndex s hd ⊕ LeafyIndex s hd) :
    terminalPool (clusterParent s hd) (order s hd) (.inr k) =
      (wingPool s (wing s (k.elim Subtype.val Subtype.val)).val).map (·+2) := by
  rw [site_orders]
  change (sitePool s _).map _ = _
  have e : (Fintype.equivFin (DeepWing s)) (wing s (k.elim Subtype.val Subtype.val)) =
      k.elim Subtype.val Subtype.val := wingIndex_wing s _
  rw [←sitePool_eq_wingPool s, e]
  cases k <;> rfl

theorem bare_parent_pools :
    univ.val.map (fun i : BareIndex s hd =>
      terminalPool (clusterParent s hd) (order s hd) (.inr (.inl i))) =
      (bareWingPools s).map (fun H => H.map (·+2)) := by
  simp only [wing_orders,bareWingPools,Multiset.map_map,Function.comp_def,Sum.elim_inl]
  exact bag_reindex (bareEquiv s hd) (fun a : BareWing s => (wingPool s a.val.val).map (·+2))

theorem leafy_parent_parameters :
    univ.val.map (fun j : LeafyIndex s hd =>
      (weight s hd j,terminalPool (clusterParent s hd) (order s hd) (.inr (.inr j)))) =
      (leafyWings s).map (fun w => (w.directLeaves + 1,w.clusters.map (·+2))) := by
  simp only [weight,wing_leafCount,wing_orders,leafyWings,Multiset.map_map,Function.comp_def,Sum.elim_inr]
  exact bag_reindex (leafyEquiv s hd) (fun a : LeafyWing s =>
    (Fintype.card (WingLeaf s a.val.val)+1,(wingPool s a.val.val).map (·+2)))

theorem bare_orders_from_pools (hc : 0 < countAt s hd (.inl none)) :
    (actualModel s hd hc).bare = (bareWingPools s).map (fun H => H.map (·+2)) :=
  bare_parent_pools s hd

theorem leafy_orders_from_parameters (hc : 0 < countAt s hd (.inl none)) :
    (actualModel s hd hc).leafy =
      (leafyWings s).map (fun w => (w.directLeaves + 1,w.clusters.map (·+2))) :=
  leafy_parent_parameters s hd

end
end DiameterSix.LeafySource
