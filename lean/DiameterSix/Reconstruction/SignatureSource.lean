import DiameterSix.Reconstruction.GeometryBase
import DiameterSix.ThreeSource

/-! Canonical reconstruction of the presented core for three-colour observations.
The split into bare and leafy wing roots is computed from the original parent
map. Every original leaf, including a direct centre or wing leaf, is reattached. -/

namespace DiameterSix.LeafySource
open Classical Finset SimpleGraph Assembly LevelsSteiner LevelsMarkings Geometry
open Graph ThreeSpin
noncomputable section

def liftIso {V W L : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : L → W) :
    attachLeaves G (fun l => e.symm (p l)) ≃g attachLeaves H p where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl L)
  map_rel_iff' := by
    rintro (v|l) (w|m)
    · exact e.map_adj_iff
    · exact e.toEquiv.apply_eq_iff_eq_symm_apply
    · exact e.toEquiv.apply_eq_iff_eq_symm_apply
    · rfl

private def optionSite (I : Type*) : Unit ⊕ I ≃ Option I where
  toFun := Sum.elim (fun _ => none) some
  invFun := Option.elim' (.inl ()) Sum.inr
  left_inv := by rintro (⟨⟩|i) <;> rfl
  right_inv := by rintro (_|i) <;> rfl

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable (s : Levels A B C) (hd : s.graph.diam = 6)

/-- Actual parent of each original leaf in the centre, wing, cluster labelling. -/
def parentInCore (l : OriginalLeaves s.graph) : Geometry.K s :=
  (coreIso s hd).symm (originalParent s.graph (levels_is_tree s).isConnected (card_gt_two s hd) l)

def countAt (u : Geometry.K s) := ThreeSpin.leafCount (parentInCore s hd) u

abbrev BareIndex := {i : Wing s // countAt s hd (.inl (some i)) = 0}
abbrev LeafyIndex := {i : Wing s // ¬countAt s hd (.inl (some i)) = 0}

private def wingIndexEquiv : BareIndex s hd ⊕ LeafyIndex s hd ≃ Wing s :=
  Equiv.sumCompl _

def siteEquiv : Unit ⊕ (BareIndex s hd ⊕ LeafyIndex s hd) ≃ Site s :=
  (Equiv.sumCongr (Equiv.refl _) (wingIndexEquiv s hd)).trans (optionSite (Wing s))

private def trunkIso : centralStar (BareIndex s hd ⊕ LeafyIndex s hd) ≃g Cuts.trunk (Wing s) where
  toEquiv := siteEquiv s hd
  map_rel_iff' := by
    rintro (⟨⟩|i) (⟨⟩|j) <;>
      simp [siteEquiv,optionSite,Cuts.trunk,centralStar,attachLeaves]

def clusterParent (c : Cluster s) : Unit ⊕ (BareIndex s hd ⊕ LeafyIndex s hd) :=
  (siteEquiv s hd).symm (site s c)

def numberedCore :
    attachLeaves (centralStar (BareIndex s hd ⊕ LeafyIndex s hd)) (clusterParent s hd) ≃g
      Cuts.core (site s) :=
  liftIso (trunkIso s hd) (site s)

/-- The presented parent of a direct or terminal leaf is computed from its
unique original neighbour. -/
def leafParent (l : OriginalLeaves s.graph) :
    ThreeSpin.CoreVertices (BareIndex s hd) (LeafyIndex s hd) (Cluster s) :=
  (numberedCore s hd).symm (parentInCore s hd l)

/-- A diameter-six tree with arbitrary leaf adjacency at its centre and wings
has the presented-tree form required by the three-colour transfer. -/
def presentedIso :
    presentedTree (clusterParent s hd) (leafParent s hd) ≃g s.graph :=
  (liftIso (numberedCore s hd) (parentInCore s hd)).trans
    ((liftIso (coreIso s hd)
      (originalParent s.graph (levels_is_tree s).isConnected (card_gt_two s hd))).trans
      (pruningIso s.graph (levels_is_tree s).isConnected (card_gt_two s hd)))

theorem count_leafParent (v : ThreeSpin.CoreVertices (BareIndex s hd) (LeafyIndex s hd) (Cluster s)) :
    ThreeSpin.leafCount (leafParent s hd) v = countAt s hd (numberedCore s hd v) := by
  unfold countAt ThreeSpin.leafCount leafParent
  congr 1
  ext l
  simp only [mem_filter,mem_univ,true_and]
  exact (numberedCore s hd).toEquiv.symm_apply_eq

theorem center_count : ThreeSpin.leafCount (leafParent s hd) (.inl (.inl ())) =
    countAt s hd (.inl none) := count_leafParent s hd _

theorem bare_count (i : BareIndex s hd) :
    ThreeSpin.leafCount (leafParent s hd) (.inl (.inr (.inl i))) = 0 := by
  rw [count_leafParent]
  exact i.property

theorem leafy_count (j : LeafyIndex s hd) :
    ThreeSpin.leafCount (leafParent s hd) (.inl (.inr (.inr j))) =
      countAt s hd (.inl (some j.val)) := count_leafParent s hd _

theorem cluster_count (c : Cluster s) :
    ThreeSpin.leafCount (leafParent s hd) (.inr c) = countAt s hd (.inr c) :=
  count_leafParent s hd _

theorem cluster_count_pos (c : Cluster s) : 0 < countAt s hd (.inr c) := by
  obtain ⟨v,hv,he⟩ := c.property
  let l : Leaf s c := ⟨v,hv,he⟩
  let orig : OriginalLeaves s.graph := ⟨v,eligible_originalLeaf s hv⟩
  have hpar : parentInCore s hd orig = .inr c := by
    apply (coreIso s hd).injective
    change (coreIso s hd) ((coreIso s hd).symm _) = _
    rw [RelIso.apply_symm_apply]
    apply Subtype.ext
    exact orig.property.unique orig.property.exists.choose_spec (leaf_at_cluster s c l)
  unfold countAt ThreeSpin.leafCount
  rw [card_pos]
  exact ⟨orig,by simp [hpar]⟩

end
end DiameterSix.LeafySource
