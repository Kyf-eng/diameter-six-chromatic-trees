import DiameterSix.SpinLeaves
import DiameterSix.Assembly

/-! # Conditioning on the central color

Each vertex can have its own activity as a function of color.  Attaching a
family of leaves changes only the activities at their parents.  Applying this
twice gives the product of the wing responses on an actual height-two tree. -/

noncomputable section
open Classical Finset SimpleGraph
namespace DiameterSix.Graph

variable {U L W K F : Type*} [Fintype K] [CommRing F]

/-- The response of one neighbor of fixed activity to the parent's color. -/
def branchResponse (h b : K → F) (k : K) : F := (∑ i, h i) + h k * b k

variable [Fintype L]

/-- An effective vertex activity incorporating all new children of that vertex. -/
def absorbedActivity (p : L → U) (A : U ⊕ L → K → F) (b : K → F) (v : U) (k : K) : F :=
  A (.inl v) k * ∏ l ∈ univ.filter (fun l => p l = v), branchResponse (A (.inr l)) b k

variable [Fintype U] [Fintype W]

/-- Elimination leaves the old graph with explicitly updated vertex activities. -/
theorem vertexSpin_absorbLeaves (T : SimpleGraph U) (p : L → U) (A : U ⊕ L → K → F)
    (b : K → F) :
    vertexSpinEval (attachLeaves T p) A b = vertexSpinEval T (absorbedActivity p A b) b := by
  classical
  rw [vertexSpin_attachLeaves]
  unfold vertexSpinEval
  apply sum_congr
  · ext; simp
  intro c _
  have fibers :
      (∏ v, ∏ l ∈ univ.filter (fun l => p l = v), branchResponse (A (.inr l)) b (c v)) =
      ∏ l, branchResponse (A (.inr l)) b (c (p l)) := by
    calc
      _ = ∏ v, ∏ l ∈ univ.filter (fun l => p l = v), branchResponse (A (.inr l)) b (c (p l)) :=
        prod_congr rfl fun _ _ => prod_congr rfl fun l hl => by rw [(mem_filter.mp hl).2]
      _ = _ := prod_fiberwise univ p _
  unfold absorbedActivity
  rw [prod_mul_distrib, fibers]
  change _ = ((∏ v, A (.inl v) (c v)) * (∏ l, branchResponse (A (.inr l)) b (c (p l)))) *
    ∏ e ∈ T.edgeFinset, (1 + if (e.map c).IsDiag then b (c e.out.1) else 0)
  unfold branchResponse
  ring

/-- An actual star, with center `Sum.inl ()` and one spoke for each wing. -/
def centralStar (W : Type*) : SimpleGraph (Unit ⊕ W) :=
  attachLeaves (⊥ : SimpleGraph Unit) (fun _ : W => ())

private theorem botEdges [Fintype (⊥ : SimpleGraph Unit).edgeSet] :
    (⊥ : SimpleGraph Unit).edgeFinset = ∅ := by
  ext e
  simp [mem_edgeFinset]

/-- Conditional on the color of the center, each wing contributes
its own response independently. -/
theorem vertexSpin_centralStar (A : Unit ⊕ W → K → F) (b : K → F) :
    vertexSpinEval (centralStar W) A b =
      ∑ k, A (.inl ()) k * ∏ w, branchResponse (A (.inr w)) b k := by
  classical
  rw [centralStar,vertexSpin_attachLeaves]
  simp only [botEdges, prod_empty, mul_one, Fintype.prod_unique, branchResponse]
  convert (Equiv.funUnique Unit K).sum_comp
    (fun k => A (.inl ()) k * ∏ w, ((∑ i, A (.inr w) i) + A (.inr w) k * b k)) using 1
  apply sum_congr
  · ext; simp
  · intro c _; rfl

/-- Center-conditioned product on a height-two core built from a star by
attaching the terminal vertices to their hubs (or directly to the center). -/
theorem vertexSpin_twoLevel (p : L → Unit ⊕ W) (A : (Unit ⊕ W) ⊕ L → K → F) (b : K → F) :
    vertexSpinEval (attachLeaves (centralStar W) p) A b =
      ∑ k, absorbedActivity p A b (.inl ()) k *
        ∏ w, branchResponse (absorbedActivity p A b (.inr w)) b k := by
  rw [vertexSpin_absorbLeaves,vertexSpin_centralStar]

section TreeShells
open DiameterSix.Assembly
variable {A B C V : Type*}

/-- The three shells of a rooted graph presented as three successive
attachments, one for each edge to the previous shell. -/
def shellGraph (s : Levels A B C) : SimpleGraph (((Unit ⊕ A) ⊕ B) ⊕ C) :=
  attachLeaves (attachLeaves (centralStar A) (fun j : B => Sum.inr (s.parent₂ j)))
    (fun t : C => Sum.inr (s.parent₃ t))

private def shellEquiv : (((Unit ⊕ A) ⊕ B) ⊕ C) ≃ Vertices A B C where
  toFun
    | .inl (.inl (.inl v)) => .inl v
    | .inl (.inl (.inr a)) => .inr (.inl a)
    | .inl (.inr b) => .inr (.inr (.inl b))
    | .inr c => .inr (.inr (.inr c))
  invFun
    | .inl v => .inl (.inl (.inl v))
    | .inr (.inl a) => .inl (.inl (.inr a))
    | .inr (.inr (.inl b)) => .inl (.inr b)
    | .inr (.inr (.inr c)) => .inr c
  left_inv := by rintro (((_|_)|_)|_) <;> rfl
  right_inv := by rintro (_ | (_ | (_|_))) <;> rfl

/-- Reassociation of the disjoint unions respects precisely the undirected
parent edges used by the three-shell assembly theorem. -/
def shellGraphIso (s : Levels A B C) : shellGraph s ≃g s.graph where
  toEquiv := shellEquiv
  map_rel_iff' := by
    rintro (((u|a)|b)|c) (((v|d)|f)|h) <;>
      simp [shellGraph,centralStar,attachLeaves,Levels.graph,Levels.parent,shellEquiv,eq_comm]

variable [Fintype A] [Fintype B] [Fintype C]

/-- The center-weighted product obtained from the given shell parent maps. -/
def shellSpinProduct (s : Levels A B C) (a b : K → F) : F :=
  let inner := absorbedActivity (fun t : C => (Sum.inr (s.parent₃ t) : (Unit ⊕ A) ⊕ B))
    (fun _ => a) b
  let hubs := absorbedActivity (fun j : B => (Sum.inr (s.parent₂ j) : Unit ⊕ A)) inner b
  ∑ k, hubs (.inl ()) k * ∏ j : A, branchResponse (hubs (.inr j)) b k

theorem spin_shellGraph (s : Levels A B C) (a b : K → F) :
    spinEval (shellGraph s) a b = shellSpinProduct s a b := by
  change vertexSpinEval (shellGraph s) (fun _ => a) b = _
  rw [shellGraph, vertexSpin_absorbLeaves, vertexSpin_twoLevel]
  rfl

/-- Actual input-tree spin evaluation as a product over its wings, summed
over its central color. Each wing response uses the actual shell fibers. -/
theorem spin_treeCentre [Fintype V] (T : SimpleGraph V) [Fintype T.edgeSet] (hT : T.IsTree)
    (r : V) (hr : ∀ v, T.dist v r ≤ 3) (a b : K → F) :
    spinEval T a b = shellSpinProduct (levelsOfTree T hT.isConnected r) a b := by
  classical
  let s := levelsOfTree T hT.isConnected r
  let i : shellGraph s ≃g T := (shellGraphIso s).trans (treeLevelIso T hT r hr)
  have hTree : (shellGraph s).IsTree :=
    ⟨i.connected_iff.mpr hT.isConnected, fun _ q hq =>
      hT.IsAcyclic (q.map i.toHom) ((Walk.map_isCycle_iff_of_injective i.injective).mpr hq)⟩
  calc
    spinEval T a b = spinEval (shellGraph s) a b :=
      (spinEval_eq_of_ordinaryCSFEq hTree hT (ordinaryCSFEq_of_iso i) a b).symm
    _ = _ := spin_shellGraph s a b

/-- Equality of ordinary CSFs for a diameter-six input and an arbitrary
finite tree gives equality of their true center-conditioned wing products.
The centers are determined by the graph distance bound. -/
theorem centreProducts_of_ordinaryCSFEq {P Q : Type*} [Fintype P] [Fintype Q]
    (G : SimpleGraph P) (H : SimpleGraph Q) [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hG : G.IsTree) (hH : H.IsTree) (hd : G.diam = 6) (he : OrdinaryCSFEq G H) :
    ∃ r : P, ∃ s : Q, (∀ v, G.dist v r ≤ 3) ∧ (∀ v, H.dist v s ≤ 3) ∧
      ∀ a b : K → F, shellSpinProduct (levelsOfTree G hG.isConnected r) a b =
        shellSpinProduct (levelsOfTree H hH.isConnected s) a b := by
  obtain ⟨r,hr,_⟩ := diameterSixCentre hG hd
  obtain ⟨s,hs,_⟩ := diameterSixCentre hH ((diam_eq_of_ordinaryCSFEq hG hH he).symm.trans hd)
  refine ⟨r,s,hr,hs,fun a b => ?_⟩
  rw [← spin_treeCentre G hG r hr, ← spin_treeCentre H hH s hs]
  exact spinEval_eq_of_ordinaryCSFEq hG hH he a b

end TreeShells

end DiameterSix.Graph
