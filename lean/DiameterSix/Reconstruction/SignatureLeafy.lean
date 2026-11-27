import DiameterSix.Reconstruction.SignatureSource
import DiameterSix.Reconstruction.GeometryMixed

/-! The three-colour observable of a diameter-six level graph with a
leaf-adjacent centre is read directly from its ordinary CSF. -/

namespace DiameterSix.LeafySource
open Classical Finset SimpleGraph Assembly LevelsSteiner LevelsMarkings Geometry
open Graph ThreeSpin
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable (s : Levels A B C) (hd : s.graph.diam = 6)

/-- This is the actual cluster order, one more than the number of original
leaves at that specific cluster centre. -/
def order (c : Cluster s) := countAt s hd (.inr c) + 1

theorem countAt_eq_original (v : Geometry.K s) :
    countAt s hd v = CoreTypesGraph.leafCount (levelParent s hd) (coreEquiv s hd v) := by
  unfold countAt ThreeSpin.leafCount CoreTypesGraph.leafCount
  congr 1
  ext l
  simp only [mem_filter,mem_univ,true_and]
  exact (coreIso s hd).toEquiv.symm_apply_eq

theorem order_eq (c : Cluster s) : order s hd c = Fintype.card (Leaf s c) + 1 := by
  rw [order,countAt_eq_original,cluster_leafCount]

def weight (j : LeafyIndex s hd) := countAt s hd (.inl (some j.val)) + 1

def centerWeight := countAt s hd (.inl none) + 1

private def centerDegree :=
  (terminalPool (clusterParent s hd) (order s hd) (.inl ())).card +
    Fintype.card (BareIndex s hd) + Fintype.card (LeafyIndex s hd)

private theorem roles (hc : 0 < countAt s hd (.inl none)) :
    realizesRoles (leafParent s hd) (centerWeight s hd) (weight s hd) (order s hd) := by
  rintro ((u | (i|j)) | c)
  · cases u
    simp [coreRole,center_count,centerWeight,Nat.ne_of_gt hc]
  · simp [coreRole,bare_count]
  · simp [coreRole,leafy_count,weight,j.property]
  · simp [coreRole,cluster_count,order,Nat.ne_of_gt (cluster_count_pos s hd c)]

private theorem nonemptyBare (i : BareIndex s hd) :
    0 < (terminalPool (clusterParent s hd) (order s hd) (.inr (.inl i))).card := by
  obtain ⟨c,hc⟩ := cluster_at_wing s i.val
  unfold terminalPool
  rw [Multiset.card_map, ← Finset.card_def,card_pos]
  refine ⟨c,?_⟩
  simp only [mem_filter,mem_univ,true_and]
  exact (siteEquiv s hd).symm_apply_eq.mpr hc

private theorem degree_spec : centerDegree s hd - 1 + 1 = centerDegree s hd := by
  have hW : 2 ≤ Fintype.card (Wing s) := by
    simpa [Wing,siteCount,DeepWing] using two_deep_of_diameter_six s hd
  have e : BareIndex s hd ⊕ LeafyIndex s hd ≃ Wing s := Equiv.sumCompl _
  have h := Fintype.card_congr e
  rw [Fintype.card_sum] at h
  unfold centerDegree
  omega

/-- Assign the actual leaf and terminal parents to the abstract three-colour
model. The only structural input is the presence of a direct centre leaf. -/
def actualModel (hc : 0 < countAt s hd (.inl none)) :
    LeafyModel (BareIndex s hd) (LeafyIndex s hd) (Cluster s) (OriginalLeaves s.graph) where
  parent := clusterParent s hd
  leafParent := leafParent s hd
  centerWeight := centerWeight s hd
  centerExcess := centerDegree s hd - 1
  weights := weight s hd
  orders := order s hd
  roles := roles s hd hc
  nonemptyBare := nonemptyBare s hd
  degree := degree_spec s hd

private theorem core_order :
    Fintype.card (ThreeSpin.CoreVertices (BareIndex s hd) (LeafyIndex s hd) (Cluster s))
      = Fintype.card (Graph.CoreVertices s.graph) :=
  Fintype.card_congr ((numberedCore s hd).toEquiv.trans (coreEquiv s hd))

variable {A' B' C' : Type*} [Fintype A'] [Fintype B'] [Fintype C']

/-- Equality compares the leaf-adjacent centre observations on the actual
independently numbered three-shell graphs. The ordinary cut data supply
the common core order used to cancel the normalization. -/
theorem observable_eq_of_ordinaryCSFEq (t : Levels A' B' C') (he : t.graph.diam = 6)
    (hs : 0 < countAt s hd (.inl none)) (ht : 0 < countAt t he (.inl none))
    (h : Graph.OrdinaryCSFEq s.graph t.graph)
    (x y : ℚ) (hx : x ≠ 1) (hy : y ≠ 0) (hy1 : y ≠ 1) (hxy : x ≠ y) :
    (actualModel s hd hs).observable x y = (actualModel t he ht).observable x y := by
  apply LeafyModel.observable_of_ordinaryCSFEq _ _ x y hx hy hy1 hxy
  · have hs' := ordinaryCSFEq_of_iso (presentedIso s hd)
    have ht' := ordinaryCSFEq_of_iso (presentedIso t he)
    exact fun n => (hs' n).trans ((h n).trans (ht' n).symm)
  · have hc := (leaf_and_core_cards_of_ordinaryCSFEq s.graph (levels_is_tree s) (levels_is_tree t)
        (card_gt_two s hd) h).2
    exact (core_order s hd).trans (hc.trans (core_order t he).symm)

end
end DiameterSix.LeafySource
