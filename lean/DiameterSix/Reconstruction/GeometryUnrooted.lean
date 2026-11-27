import DiameterSix.Reconstruction.GeometrySole
import DiameterSix.Reconstruction.BareReconstruction

/-! Location of a bare centre as a predicate on the vertices of an
arbitrary unrooted tree. The comparison diameter is recovered from the input. -/

namespace DiameterSix.Geometry
open Classical SimpleGraph Graph Assembly LevelsMarkings LevelsSteiner CoreTypesGraph
noncomputable section

variable {V W : Type*}

def NoAdjacentOriginalLeaf (G : SimpleGraph V) (v : V) : Prop :=
  ∀ w, G.Adj v w → ¬originalLeaf G w

theorem noAdjacentOriginalLeaf_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    NoAdjacentOriginalLeaf G v ↔ NoAdjacentOriginalLeaf H (e v) := by
  constructor
  · intro h w ha
    obtain ⟨u,rfl⟩ := e.surjective w
    exact (originalLeaf_iff_iso e u).not.mp (h u (e.map_adj_iff.mp ha))
  · intro h w ha
    exact (originalLeaf_iff_iso e w).not.mpr (h _ (e.map_adj_iff.mpr ha))

theorem bareAt_iff_noAdjacentOriginalLeaf {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (s : Levels A B C) (hd : s.graph.diam = 6) (o : Site s) :
    BareAt s hd o ↔ NoAdjacentOriginalLeaf s.graph (pivot s o) := by
  have pos := leafCount_pos s.graph (levels_is_tree s).isConnected (card_gt_two s hd) (coreEquiv s hd (.inl o))
  constructor
  · intro h w ha hl
    exact (pos.mpr ⟨w,ha,hl⟩).ne' h
  · intro h
    apply Nat.eq_zero_of_not_pos
    intro hp
    obtain ⟨w,ha,hl⟩ := pos.mp hp
    exact h w ha hl

variable [Fintype V] [Fintype W]

theorem levelsIso_centre (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6) :
    levelsIso G g d R = ProperSpin.centre G g d := by
  apply (diameterSixCentre g d).unique _ (ProperSpin.centre_bound G g d)
  intro v
  obtain ⟨u,rfl⟩ := (levelsIso G g d).surjective v
  rw [SimpleGraph.dist_comm]
  apply (SimpleGraph.dist_le ((rootPath (centreLevels G g d) u).map (levelsIso G g d).toHom)).trans
  rw [Walk.length_map]
  rcases u with x | (a | (b | c))
  · cases x
    norm_num [rootPath]
  · norm_num [rootPath]
  · norm_num [rootPath]
  · norm_num [rootPath]

theorem bareAt_centreLevels_iff (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6) :
    BareAt (centreLevels G g d) (levels_diameter G g d) none ↔
      NoAdjacentOriginalLeaf G (ProperSpin.centre G g d) := by
  calc
    _ ↔ NoAdjacentOriginalLeaf (centreLevels G g d).graph R := bareAt_iff_noAdjacentOriginalLeaf _ _ none
    _ ↔ NoAdjacentOriginalLeaf G (levelsIso G g d R) := noAdjacentOriginalLeaf_iso _ _
    _ ↔ _ := (congrArg (NoAdjacentOriginalLeaf G) (levelsIso_centre G g d)).to_iff

/-- Ordinary colourings recognize the absence of an original leaf adjacent
to the unique geometric centre across arbitrary finite unrooted trees. -/
theorem bareCentre_against_arbitrary (G : SimpleGraph V) (H : SimpleGraph W)
    (g : G.IsTree) (h : H.IsTree) (d : G.diam = 6) (hx : OrdinaryCSFEq G H) :
    let e := (diam_eq_of_ordinaryCSFEq g h hx).symm.trans d
    NoAdjacentOriginalLeaf G (ProperSpin.centre G g d) ↔ NoAdjacentOriginalLeaf H (ProperSpin.centre H h e) := by
  let e := (diam_eq_of_ordinaryCSFEq g h hx).symm.trans d
  change _ ↔ NoAdjacentOriginalLeaf H (ProperSpin.centre H h e)
  rw [←bareAt_centreLevels_iff,←bareAt_centreLevels_iff]
  have a := ordinaryCSFEq_of_iso (levelsIso G g d)
  have b := ordinaryCSFEq_of_iso (levelsIso H h e)
  exact centreBare_iff_of_csf _ _ _ _ (fun n => (a n).trans ((hx n).trans (b n).symm))

end
end DiameterSix.Geometry
