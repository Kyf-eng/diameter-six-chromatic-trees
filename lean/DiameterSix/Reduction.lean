import DiameterSix.Assembly
import DiameterSix.ColorSeparation
import DiameterSix.ProperReconstruction

/-! The target theorem for unrooted trees and its reduction to equality
of the signatures of their geometric centres. -/

namespace DiameterSix
open SimpleGraph Assembly Graph
noncomputable section
universe u v

/-- The unrestricted diameter-six claim, starting with ordinary proper colorings. -/
def DiameterSixReconstruction : Prop :=
  ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W), G.IsTree → H.IsTree →
    G.diam = 6 → OrdinaryCSFEq G H → Nonempty (G ≃g H)

/-- The geometric signature is computed from actual neighbor fibres in the
three distance shells of the unique centre. -/
def centralSignature {V : Type*} [Fintype V] (G : SimpleGraph V) (g : G.IsTree)
    (d : G.diam = 6) : Multiset (Multiset ℕ) := by
  classical
  exact (levelsOfTree G g.isConnected (diameterSixCentre g d).exists.choose).signature

theorem iso_of_centralSignature_eq {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
    (d : G.diam = 6) (e : H.diam = 6)
    (eqsig : centralSignature G g d = centralSignature H h e) : Nonempty (G ≃g H) := by
  classical
  let au := (diameterSixCentre g d).exists
  let av := (diameterSixCentre h e).exists
  exact ⟨(treeLevelIso G g au.choose au.choose_spec).symm.trans
    (((levelsOfTree G g.isConnected au.choose).isoOfSignature
      (levelsOfTree H h.isConnected av.choose) eqsig).trans
      (treeLevelIso H h av.choose av.choose_spec))⟩

/-- Equality of the centre signatures suffices for reconstruction. Ordinary
colouring equality first determines the diameter of the comparison tree;
the matching signatures then give an unrooted graph isomorphism. -/
theorem diameterSix_of_signature_recovery
    (recover : ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
      (d : G.diam = 6) (e : H.diam = 6), OrdinaryCSFEq G H →
      centralSignature G g d = centralSignature H h e) :
    DiameterSixReconstruction.{u,v} := by
  classical
  intro V W _ _ G H g h d hX
  have e : H.diam = 6 := (diam_eq_of_ordinaryCSFEq g h hX).symm.trans d
  exact iso_of_centralSignature_eq G H g h d e (recover G H g h d e hX)

/-- Only the case in which both true cores contain bare vertices remains.
The other branch is solved directly from ordinary colourings, and equality
of properness and diameter is proved before calling the residual argument. -/
theorem diameterSix_of_bare_signature_recovery
    (recover : ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
      (d : G.diam = 6) (e : H.diam = 6), ¬ AllLeafy G → ¬ AllLeafy H → OrdinaryCSFEq G H →
      centralSignature G g d = centralSignature H h e) : DiameterSixReconstruction.{u,v} := by
  classical
  intro V W _ _ G H g h d hX
  by_cases proper : AllLeafy G
  · exact ProperSpin.proper_against_arbitrary G H g h d proper hX
  · have bareH := (allLeafy_iff_of_diameterSix G g h d hX).not.mp proper
    have e := (diam_eq_of_ordinaryCSFEq g h hX).symm.trans d
    exact iso_of_centralSignature_eq G H g h d e (recover G H g h d e proper bareH hX)

end
end DiameterSix
