import DiameterSix.Reconstruction.SignaturePairMarks
import Mathlib.Order.Interval.Set.Infinite

/-! Interpolate the first marked coefficient in the red weight. At x=1
the terminal weights disappear while the excess degrees remain visible. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph Graph ThreeSpin CoreTypesGraph Polynomial
open scoped Polynomial
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

private def vertexTerm (G : SimpleGraph V) (n : V → ℕ) (v : V) : ℚ[X] :=
  X^(n v+1)*C (2^(G.degree v-1) : ℚ)

def pairResponse (G : SimpleGraph V) (n : V → ℕ) (a b : V) : ℚ[X] :=
  C ((2:ℚ)^(G.degree a-1)-2^((G.degree a-1)+(G.degree b-1))) *
    ∑ i ∈ pairNeighbours G a b a, vertexTerm G n i.val +
  C ((2:ℚ)^(G.degree b-1)-2^((G.degree a-1)+(G.degree b-1))) *
    ∑ i ∈ pairNeighbours G a b b, vertexTerm G n i.val

theorem evalResponse (G : SimpleGraph V) (n : V → ℕ) (a b : V) (x : ℚ) :
    (pairResponse G n a b).eval x =
      (2^(G.degree a-1)-2^((G.degree a-1)+(G.degree b-1))) *
        (∑ i ∈ pairNeighbours G a b a,jointWeight G n x 2 i.val) +
      (2^(G.degree b-1)-2^((G.degree a-1)+(G.degree b-1))) *
        (∑ i ∈ pairNeighbours G a b b,jointWeight G n x 2 i.val) := by
  simp [pairResponse,vertexTerm,jointWeight,eval_finset_sum]

abbrev rowFn (G : SimpleGraph V) (n : V → ℕ) (v : V) := (G.degree v - 1,n v + 1)

theorem sum_types {R : Type*} [AddCommMonoid R] (G : SimpleGraph V) (g : G.IsTree)
    (hn : 2 < Fintype.card V) (f : ℕ × ℕ → R) :
    ∑ v, f (rowFn (prunedGraph G) (ThreeSpin.leafCount (originalParent G g.isConnected hn)) v) =
      ((jointTypes G g hn).map f).sum := by
  simp only [jointTypes,degreeLeaves,Finset.sum,Multiset.map_map,Function.comp_def,rowFn]
  rfl

section Comparison
variable (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
    (gn : 2 < Fintype.card V) (hn : 2 < Fintype.card W)
    (hx : OrdinaryCSFEq G H)
private abbrev P := prunedGraph G
private abbrev Q := prunedGraph H
private abbrev ng := ThreeSpin.leafCount (originalParent G g.isConnected gn)
private abbrev nh := ThreeSpin.leafCount (originalParent H h.isConnected hn)
variable (a b : CoreVertices G) (c d : CoreVertices H)

include hx in
theorem sum_other_types {R : Type*} [AddCancelCommMonoid R] (f : ℕ × ℕ → R)
    (ab : a ≠ b) (cd : c ≠ d) (ha : rowFn (P G) (ng G g gn) a = rowFn (Q H) (nh H h hn) c)
    (hb : rowFn (P G) (ng G g gn) b = rowFn (Q H) (nh H h hn) d) :
    (∑ u : OutsidePair a b, f (rowFn (P G) (ng G g gn) u.val)) =
      (∑ u : OutsidePair c d, f (rowFn (Q H) (nh H h hn) u.val)) := by
  have all := (sum_types G g gn f).trans
    ((congrArg (fun v : Multiset (ℕ × ℕ) => (v.map f).sum)
      (jointTypes_of_ordinaryCSFEq G H g h gn hn hx)).trans (sum_types H h hn f).symm)
  rw [sum_split_pair a b ab, sum_split_pair c d cd,ha,hb] at all
  exact add_left_cancel all

theorem bare_coordinates {I : Type*} [Fintype I] (n : I → ℕ) {a b : I}
    (S : bareVertices n = {a,b}) : n a = 0 ∧ n b = 0 :=
  ⟨(mem_filter.mp (show a ∈ bareVertices n by rw [S];simp)).2,
   (mem_filter.mp (show b ∈ bareVertices n by rw [S];simp)).2⟩

private theorem expand_at_pair {U : Type*} [Fintype U] (K : SimpleGraph U) (a b : U)
    (dis : Disjoint (pairNeighbours K a b a) (pairNeighbours K a b b))
    (w : OutsidePair a b → ℚ) (k l : ℕ) (y z : ℚ) :
    BareNeighbours.pairRed (pairNeighbours K a b a) (pairNeighbours K a b b) w k l y z =
      (1+z*(y^k+y^l-y^(k+l)))*(∑ i,w i) +
      z*(y⁻¹-1)*((y^k-y^(k+l))*(∑ i ∈ pairNeighbours K a b a,w i) +
        (y^l-y^(k+l))*(∑ i ∈ pairNeighbours K a b b,w i)) :=
  BareNeighbours.pairRed_expansion _ _ dis w k l y z

include hx in
/-- Order the two adjacent bare vertices by matching their excess degrees.
The polynomial obtained by weighting the two outside neighbour sums is
then intrinsic, including its value at x=1 where the spin transfer itself
has a denominator. -/
theorem pairResponse_eq
    (ab : (P G).Adj a b) (cd : (Q H).Adj c d)
    (BG : bareVertices (ng G g gn) = {a,b}) (BH : bareVertices (nh H h hn) = {c,d})
    (posG : ∀ u,(0 : ℕ) < (P G).degree u) (posH : ∀ v, 0 < (Q H).degree v)
    (disG : Disjoint (pairNeighbours (P G) a b a) (pairNeighbours (P G) a b b))
    (disH : Disjoint (pairNeighbours (Q H) c d c) (pairNeighbours (Q H) c d d))
    (ha : (P G).degree a-1 = (Q H).degree c-1)
    (hb : (P G).degree b-1 = (Q H).degree d-1) :
    pairResponse (P G) (ng G g gn) a b = pairResponse (Q H) (nh H h hn) c d := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (2 : ℚ)).mono
  intro x h2
  have h2' : 2 < x := h2
  have h1 : x ≠ 1 := by linarith
  have hne : x ≠ 2 := ne_of_gt h2'
  have hh := firstMarks_of_ordinaryCSFEq G H g h gn hn hx x 2 h1 (by norm_num) (by norm_num) hne
  rw [adjacent_pair_firstMarks _ _ ab (by rw [BG];ext;simp) posG x 2 h1 (by norm_num) hne,
    adjacent_pair_firstMarks _ _ cd (by rw [BH];ext;simp) posH x 2 h1 (by norm_num) hne] at hh
  have bg' : blueBackground (P G) 2 = blueBackground (Q H) 2 := by
    rw [blueBackground,blueBackground,(leaf_and_core_cards_of_ordinaryCSFEq G g h gn hx).2,
      (degreeLeaves_of_ordinaryCSFEq G H g h gn hn hx).2.1]
  have bg : blueBackground (Q H) 2 ≠ 0 := by unfold blueBackground;positivity
  rw [bg',ha,hb] at hh
  have eq := add_left_cancel (mul_left_cancel₀ bg hh)
  rw [expand_at_pair _ _ _ disG,expand_at_pair _ _ _ disH] at eq
  obtain ⟨ag,bl⟩ := bare_coordinates (ng G g gn) (a := a) (b := b) (by rw [BG];ext;simp)
  obtain ⟨ch,dh⟩ := bare_coordinates (nh H h hn) (a := c) (b := d) (by rw [BH];ext;simp)
  have same := sum_other_types G H g h gn hn hx a b c d (fun r => x^r.2*(2:ℚ)^r.1)
    ab.ne cd.ne (Prod.ext ha (by change ng G g gn a+1=nh H h hn c+1;rw [ag,ch]))
    (Prod.ext hb (by change ng G g gn b+1=nh H h hn d+1;rw [bl,dh]))
  change (∑ u : OutsidePair a b, jointWeight (P G) (ng G g gn) x 2 u.val) =
    (∑ u : OutsidePair c d, jointWeight (Q H) (nh H h hn) x 2 u.val) at same
  rw [same] at eq
  have unit : (x-2)/(1-x)*((2:ℚ)⁻¹-1) ≠ 0 :=
    mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr h1.symm)) (by norm_num)
  change (pairResponse _ _ _ _).eval x = (pairResponse _ _ _ _).eval x
  rw [evalResponse,evalResponse,ha,hb]
  exact mul_left_cancel₀ unit (add_left_cancel eq)

end Comparison
end
end DiameterSix.Geometry
