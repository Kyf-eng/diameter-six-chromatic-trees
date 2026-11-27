import DiameterSix.Reconstruction.GeometryPosition
import DiameterSix.ThreeSource
import DiameterSix.BareNeighbours

/-! The linear coefficient in the three-colour spin on the genuine pruned
graph. Third-colour sets lie among the bare vertices. Red sets can be
reduced to zero or one marked vertex at this coefficient. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph Graph ThreeSpin Centre PowerSeries
open scoped BigOperators
noncomputable section

variable {V : Type*} [Fintype V]

private def paint (r j : Finset V) (v : V) : Colour :=
  if v ∈ r then 0 else if v ∈ j then 2 else 1

private def reds (c : V → Colour) := univ.filter (fun v => c v = 0)
private def thirds (c : V → Colour) := univ.filter (fun v => c v = 2)

private theorem paint_colors (c : V → Colour) : paint (reds c) (thirds c) = c := by
  funext v
  rcases h : c v with ⟨k,hk⟩
  interval_cases k <;> simp [paint,reds,thirds,h]

private theorem sets_of_paint (r j : Finset V) (h : Disjoint r j) :
    reds (paint r j) = r ∧ thirds (paint r j) = j := by
  constructor <;> ext v <;> by_cases hr : v ∈ r <;> by_cases hj : v ∈ j <;>
    simp_all [reds,thirds,paint,Finset.disjoint_left]

private theorem disjoint_colors (c : V → Colour) : Disjoint (reds c) (thirds c) := by
  intro m hm hn v hv
  have hr := mem_filter.mp (hm hv)
  have hj := mem_filter.mp (hn hv)
  simp [hr.2] at hj

/-- Choose the red and third sets independently, discarding intersections.
This reindexing is purely on vertex colourings and keeps the edge term untouched. -/
private theorem sum_colors {R : Type*} [AddCommMonoid R] (F : (V → Colour) → R) :
    ∑ c, F c = ∑ r : Finset V, ∑ j : Finset V, if Disjoint r j then F (paint r j) else 0 := by
  let pairs := (univ : Finset (Finset V × Finset V)).filter fun p => Disjoint p.1 p.2
  let e : (V → Colour) ≃ ↥pairs := {
    toFun c := ⟨(reds c,thirds c),mem_filter.mpr ⟨mem_univ _,disjoint_colors c⟩⟩
    invFun p := paint p.val.1 p.val.2
    left_inv := paint_colors
    right_inv := by
      rintro ⟨⟨r,j⟩,hp⟩
      obtain ⟨hr,hj⟩ := sets_of_paint r j (mem_filter.mp hp).2
      exact Subtype.ext (Prod.ext hr hj) }
  calc
    _ = ∑ p : pairs, F (paint p.val.1 p.val.2) := by
      exact (e.symm.sum_comp F).symm
    _ = ∑ p : Finset V × Finset V, if Disjoint p.1 p.2 then F (paint p.1 p.2) else 0 := by
      rw [←sum_filter]
      exact Finset.sum_attach pairs (fun p => F (paint p.1 p.2))
    _ = _ := Fintype.sum_prod_type _

private def edgeLocal {K R : Type*} [CommRing R] (b : K → R) (c : V → K) (e : Sym2 V) : R :=
  1 + if (e.map c).IsDiag then b (c e.out.1) else 0
private def edgeProduct {K R : Type*} [CommRing R] (G : SimpleGraph V) (b : K → R) (c : V → K) : R :=
  ∏ e ∈ G.edgeFinset, edgeLocal b c e

private theorem vertexFormula {K R : Type*} [Fintype K] [CommRing R] (G : SimpleGraph V)
    (a : V → K → R) (b : K → R) :
    vertexSpinEval G a b = ∑ c, (∏ v, a v (c v)) * edgeProduct G b c := by
  unfold vertexSpinEval
  apply sum_congr rfl
  intro c _
  rfl

private abbrev interactions (G : SimpleGraph V) (y : ℚ) (z : PS) (c : V → Colour) : PS :=
  edgeProduct G (increments y z) c

/-- The contribution of one actual pair of colour classes. Values outside
the two sets are blue. -/
def paintedTerm (G : SimpleGraph V) (n : V → ℕ) (x y : ℚ) (r j : Finset V) : PS :=
  (∏ v, activity x y (n v+1) (if n v=0 then thirdActivity x y else 0) (paint r j v)) *
    interactions G y (thirdIncrement x y) (paint r j)

def bareVertices (n : V → ℕ) := univ.filter (fun v => n v=0)

private theorem painted_zero_of_bad_third (G : SimpleGraph V) (n : V → ℕ) (x y : ℚ)
    {r j : Finset V} (h : Disjoint r j) (bad : ¬ j ⊆ bareVertices n) :
    paintedTerm G n x y r j = 0 := by
  obtain ⟨v,hv,hb⟩ := Finset.not_subset.mp bad
  have hn : n v ≠ 0 := by simpa [bareVertices] using hb
  have hr : v ∉ r := fun h' => disjoint_left.mp h h' hv
  unfold paintedTerm
  rw [prod_eq_zero (mem_univ v) (by simp [paint,hr,hv,activity,hn]),zero_mul]

private theorem red_activity (G : SimpleGraph V) (n : V → ℕ) (x y : ℚ) (r j : Finset V) :
    ∃ q : PS, paintedTerm G n x y r j = X ^ r.card * q := by
  let a (v : V) := activity x y (n v+1) (if n v=0 then thirdActivity x y else 0) (paint r j v)
  let f (v : V) := if v ∈ r then C ℚ (x^(n v+1)) else a v
  have each (v : V) : a v = (if v ∈ r then (X : PS) else 1) * f v := by
    by_cases h : v ∈ r <;> simp [a,f,h,paint,activity]
  refine ⟨(∏ v, f v) * interactions G y (thirdIncrement x y) (paint r j),?_⟩
  change (∏ v, a v) * _ = _
  simp_rw [each]
  rw [prod_mul_distrib]
  have prodX : (∏ v, if v ∈ r then (X : PS) else 1) = X ^ r.card := by
    rw [←Finset.prod_filter]
    simp
  rw [prodX,mul_assoc]

private theorem red_coeff_zero (G : SimpleGraph V) (n : V → ℕ) (x y : ℚ) {r j : Finset V}
    (h : 1 < r.card) : coeff ℚ 1 (paintedTerm G n x y r j) = 0 := by
  obtain ⟨q,hq⟩ := red_activity G n x y r j
  rw [hq,coeff_X_pow_mul',if_neg (by omega)]

private theorem sum_empty_single {R : Type*} [AddCommMonoid R] (f : Finset V → R)
    (hz : ∀ s, 1 < s.card → f s = 0) :
    ∑ s, f s = f ∅ + ∑ v, f {v} := by
  let singles := (univ : Finset V).image (fun v => ({v} : Finset V))
  have hne : (∅ : Finset V) ∉ singles := by simp [singles]
  have missing (u : Finset V) (h : u ∉ insert ∅ singles) : 1 < u.card := by
    by_contra! hn
    by_cases h0 : u.card = 0
    · exact h (by simp [Finset.card_eq_zero.mp h0])
    · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (by omega : u.card = 1)
      exact h (by simp [singles])
  rw [← sum_subset (s₁ := insert ∅ singles) (s₂ := univ) (subset_univ _) (fun i _ hi => hz i (missing i hi)),
    sum_insert hne,sum_image]
  intro _ _ _ _ hs
  simpa using hs

/-- First coefficient as a sum over third-colour subsets of the actual bare
vertices. The first summand has no red mark. The remaining terms have one
red mark outside the chosen third-colour set. -/
theorem pruned_first_marking (G : SimpleGraph V) {E : Type*} [Fintype E] (p : E → V) (x y : ℚ) :
    coeff ℚ 1 (vertexSpinEval G (prunedActivity x y p) (increments y (thirdIncrement x y))) =
      ∑ j ∈ (bareVertices (ThreeSpin.leafCount p)).powerset,
        (coeff ℚ 1 (paintedTerm G (ThreeSpin.leafCount p) x y ∅ j) +
         ∑ v, if v ∉ j then coeff ℚ 1 (paintedTerm G (ThreeSpin.leafCount p) x y {v} j) else 0) := by
  let n := ThreeSpin.leafCount p
  let F (c : V → Colour) := coeff ℚ 1 ((∏ v, prunedActivity x y p v (c v)) *
    interactions G y (thirdIncrement x y) c)
  have split : coeff ℚ 1 (vertexSpinEval G (prunedActivity x y p) (increments y (thirdIncrement x y))) =
      ∑ c, F c := by rw [vertexFormula,map_sum]
  rw [split,sum_colors F,sum_comm]
  let f (r j : Finset V) : ℚ := if Disjoint r j then coeff ℚ 1 (paintedTerm G n x y r j) else 0
  change (∑ j, ∑ r, f r j) = _
  rw [← sum_subset (s₁ := (bareVertices n).powerset) (s₂ := univ) (subset_univ _)
    (fun j _ hj => sum_eq_zero (fun r _ => by
      by_cases h : Disjoint r j
      · simp [f,h,painted_zero_of_bad_third G n x y h (fun h' => hj (mem_powerset.mpr h'))]
      · simp [f,h]))]
  apply sum_congr rfl
  intro j _
  rw [sum_empty_single _ (fun r hr => by simp [f,red_coeff_zero G n x y hr])]
  simp [f,n]

/-- The sum over at most one red mark on the original nonleaf skeleton. -/
def firstMarks (G : SimpleGraph V) {E : Type*} [Fintype E] (p : E → V) (x y : ℚ) : ℚ :=
  ∑ j ∈ (bareVertices (ThreeSpin.leafCount p)).powerset,
    (coeff ℚ 1 (paintedTerm G (ThreeSpin.leafCount p) x y ∅ j) +
    ∑ v, if v ∉ j then coeff ℚ 1 (paintedTerm G (ThreeSpin.leafCount p) x y {v} j) else 0)

private theorem spin_pruned (G : SimpleGraph V) (g : G.IsTree) (hn : 2 < Fintype.card V)
    (x y : ℚ) (hx : x ≠ 1) (hy : y ≠ 0) (h₁ : y ≠ 1) (hxy : x ≠ y) :
    spinEval G (originalActivity x y) (increments y (thirdIncrement x y)) =
      vertexScale x y ^ Fintype.card (CoreVertices G) *
        vertexSpinEval (prunedGraph G) (prunedActivity x y (originalParent G g.isConnected hn))
          (increments y (thirdIncrement x y)) := by
  let e := pruningIso G g.isConnected hn
  have ht : (attachLeaves (prunedGraph G) (originalParent G g.isConnected hn)).IsTree :=
    ⟨e.connected_iff.mpr g.isConnected, fun _ w hw =>
      g.IsAcyclic (w.map e.toHom) ((Walk.map_isCycle_iff_of_injective e.injective).mpr hw)⟩
  exact (spinEval_eq_of_ordinaryCSFEq ht g (ordinaryCSFEq_of_iso e) _ _).symm.trans
    (original_spin_pruned _ _ x y hx hy h₁ hxy)

/-- Ordinary input determines the first-order marking sum on the actual cores,
even before one labels a bare vertex or fixes the centre's leaf status. -/
theorem firstMarks_of_ordinaryCSFEq {W : Type*} [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (g : G.IsTree) (h : H.IsTree) (ng : 2 < Fintype.card V) (nh : 2 < Fintype.card W)
    (he : OrdinaryCSFEq G H) (x y : ℚ) (hx : x ≠ 1) (hy : y ≠ 0) (h₁ : y ≠ 1) (hxy : x ≠ y) :
    firstMarks (prunedGraph G) (originalParent G g.isConnected ng) x y =
      firstMarks (prunedGraph H) (originalParent H h.isConnected nh) x y := by
  have eq := spinEval_eq_of_ordinaryCSFEq g h he (originalActivity x y) (increments y (thirdIncrement x y))
  rw [spin_pruned G g ng x y hx hy h₁ hxy,spin_pruned H h nh x y hx hy h₁ hxy] at eq
  have hcard := congrArg Multiset.card (CoreTypesGraph.degreeLeaves_of_ordinaryCSFEq G H g h ng nh he).2.2
  simp only [CoreTypesGraph.degreeLeaves,Multiset.card_map,←Finset.card_def,card_univ] at hcard
  rw [hcard] at eq
  have unit : vertexScale x y ≠ 0 := by
    intro hz
    have bad := congrFun (original_leaf_transfers x y hx hy h₁ hxy) (1 : Colour)
    simp [branchResponse,originalActivity,hz] at bad
  have same := mul_left_cancel₀ (pow_ne_zero _ unit) eq
  exact (pruned_first_marking _ _ x y).symm.trans
    ((congrArg (coeff ℚ 1) same).trans (pruned_first_marking _ _ x y))

/-- Number of edges whose two endpoints both belong to a prescribed set. -/
def innerEdges (G : SimpleGraph V) (s : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ s).card

omit [Fintype V] in
private theorem edge_eq_pair {K R : Type*} [CommRing R] (b : K → R) (c : V → K) (u v : V) :
    edgeLocal b c s(u,v) = 1 + if c u = c v then b (c u) else 0 := by
  unfold edgeLocal
  have hout := Sym2.out_fst_mem s(u,v)
  rw [Sym2.mem_iff] at hout
  rcases hout with h | h
  · simp [h]
  · by_cases hc : c u = c v <;> simp [h,hc]

private theorem interaction_blocks (G : SimpleGraph V) (y : ℚ) (z : PS) (r j : Finset V)
    (disj : Disjoint r j) :
    interactions G y z (paint r j) =
      (0 : PS)^(innerEdges G r) * (1+z)^(innerEdges G j) *
        (C ℚ y⁻¹)^(innerEdges G (r∪j)ᶜ) := by
  let inside (s : Finset V) (e : Sym2 V) := ∀ v ∈ e, v ∈ s
  have edge (e : Sym2 V) :
      edgeLocal (increments y z) (paint r j) e =
      (if inside r e then (0 : PS) else 1) * (if inside j e then 1+z else 1) *
      (if inside (r∪j)ᶜ e then C ℚ y⁻¹ else 1) := by
    induction e using Sym2.ind with
    | _ u v =>
      rw [edge_eq_pair (increments y z) (paint r j) u v]
      have hi (a : Finset V) : inside a s(u,v) ↔ u ∈ a ∧ v ∈ a := by
        simp [inside,Sym2.mem_iff]
      simp only [hi,mem_compl,mem_union]
      by_cases ur : u ∈ r <;> by_cases vr : v ∈ r <;>
        by_cases uj : u ∈ j <;> by_cases vj : v ∈ j <;>
        simp_all [paint,increments,disjoint_left]
  calc
    _ = ∏ e ∈ G.edgeFinset, ((if inside r e then (0 : PS) else 1) *
          (if inside j e then 1+z else 1) * (if inside (r∪j)ᶜ e then C ℚ y⁻¹ else 1)) :=
      prod_congr rfl (fun e _ => edge e)
    _ = _ := by simp only [prod_mul_distrib,←prod_filter,prod_const,innerEdges,inside]

private theorem vertex_blocks (n : V → ℕ) (x y : ℚ) (r j : Finset V)
    (disj : Disjoint r j) (bare : j ⊆ bareVertices n) :
    (∏ v, activity x y (n v+1) (if n v=0 then thirdActivity x y else 0) (paint r j v)) =
      (X^r.card * C ℚ (∏ v ∈ r, x^(n v+1))) * (thirdActivity x y)^j.card *
        C ℚ (y^((r∪j)ᶜ.card)) := by
  have each (v : V) :
      activity x y (n v+1) (if n v=0 then thirdActivity x y else 0) (paint r j v) =
      (if v ∈ r then X * C ℚ (x^(n v+1)) else 1) *
      (if v ∈ j then thirdActivity x y else 1) *
      (if v ∈ (r∪j)ᶜ then C ℚ y else 1) := by
    by_cases hr : v ∈ r
    · have hj := disjoint_left.mp disj hr
      simp [paint,hr,hj,activity]
    · by_cases hj : v ∈ j
      · have hn := (mem_filter.mp (bare hj)).2
        simp [paint,hr,hj,hn,activity]
      · simp [paint,hr,hj,activity]
  simp_rw [each,prod_mul_distrib]
  simp only [←prod_filter,filter_mem_eq_inter,univ_inter,prod_const,prod_mul_distrib,map_prod,map_pow]

/-- Every term of the genuine three-colour projection depends on the
sizes of the colour sets, their three induced edge counts, and the
weights on the red vertices. This expression includes adjacent bare pairs. -/
theorem paintedTerm_blocks (G : SimpleGraph V) (n : V → ℕ) (x y : ℚ) (r j : Finset V)
    (disj : Disjoint r j) (bare : j ⊆ bareVertices n) :
    paintedTerm G n x y r j =
      (X^r.card * C ℚ (∏ v ∈ r, x^(n v+1))) *
      (thirdActivity x y)^j.card * C ℚ (y^((r∪j)ᶜ.card)) *
      ((0 : PS)^(innerEdges G r) * (1+thirdIncrement x y)^(innerEdges G j) *
        (C ℚ y⁻¹)^(innerEdges G (r∪j)ᶜ)) := by
  rw [paintedTerm,vertex_blocks n x y r j disj bare,interaction_blocks G y _ r j disj]

end
end DiameterSix.Geometry
