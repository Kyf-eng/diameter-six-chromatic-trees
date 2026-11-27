import DiameterSix.SpinLeaves
import DiameterSix.Types
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # The actual joint core degrees and adjacent leaf counts from ordinary colorings

The two colors have constant activities. Their edge interactions are affine
in the variable t. An original leaf contributes t or tz according to its
parent color. After removing one t per original leaf, the interactions at zero
split into a product over the two endpoints of each core edge.
-/

namespace DiameterSix.CoreTypesGraph
open Classical Finset Polynomial SimpleGraph DiameterSix.Graph
open scoped BigOperators Polynomial
noncomputable section

variable {U L F : Type*} [Fintype U] [Fintype L] [Field F]

def leafCount (p : L → U) (v : U) := (univ.filter fun l => p l = v).card

private def mass (x : F) (k : Bool) : F := if k then -x⁻¹ else 1
private def activity (x : F) (k : Bool) : F[X] := C (mass x k)
private def increment (x z : F) (k : Bool) : F[X] :=
  if k then C (x-1) - C (x*z)*X else X + C (x⁻¹-1)
private def selected {S : Type*} [One S] (s : S) (b : Bool) := if b then s else 1

private theorem response (x z : F) (hx : x ≠ 0) (k : Bool) :
    (∑ i, activity x i) + activity x k * increment x z k = X * C (selected z k) := by
  have hi : C x * C (x⁻¹) = (1 : F[X]) := by rw [←map_mul]; simp [hx]
  cases k <;> simp [Fintype.sum_bool, activity, mass, increment, selected, map_sub, map_neg, map_mul]
  · ring
  · linear_combination (C z * X - 1) * hi

/-- The polynomial remaining after a factor t for every attached leaf. -/
def normalized (T : SimpleGraph U) (p : L → U) (x z : F) : F[X] :=
  ∑ c : U → Bool, ((∏ v, activity x (c v)) * ∏ e ∈ T.edgeFinset,
    (1 + if (e.map c).IsDiag then increment x z (c e.out.1) else 0)) *
    ∏ l, C (selected z (c (p l)))

theorem spin_normalization (T : SimpleGraph U) (p : L → U) (x z : F) (hx : x ≠ 0) :
    spinEval (attachLeaves T p) (activity x) (increment x z) =
      X^(Fintype.card L) * normalized T p x z := by
  rw [spin_attachLeaves, normalized, mul_sum]
  apply sum_congr rfl
  intro c _
  simp only [response x z hx, prod_mul_distrib, prod_const, card_univ]
  ring_nf

private def endpoints (f : U → F) (e : Sym2 U) := ∏ v ∈ univ.filter (fun v => v ∈ e), f v

private theorem endpoints_pair (f : U → F) (v w : U) (h : v ≠ w) :
    endpoints f s(v,w) = f v * f w := by
  have he : univ.filter (fun u => u ∈ (s(v,w) : Sym2 U)) = {v,w} := by
    ext u
    simp [Sym2.mem_iff]
  unfold endpoints
  rw [he]
  simp [h]

private theorem endpoint_product (T : SimpleGraph U) (f : U → F) :
    (∏ e ∈ T.edgeFinset, endpoints f e) = ∏ v, (f v)^T.degree v := by
  simp only [endpoints, prod_filter]
  rw [prod_comm]
  apply prod_congr rfl
  intro v _
  rw [← prod_filter, prod_const, ← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]

private theorem edge_zero (T : SimpleGraph U) (c : U → Bool) (x z : F) (hx : x ≠ 0)
    (e : Sym2 U) (he : e ∈ T.edgeFinset) :
    eval 0 (1 + if (e.map c).IsDiag then increment x z (c e.out.1) else 0) =
      x⁻¹ * endpoints (fun v => selected x (c v)) e := by
  induction e using Sym2.ind with
  | _ v w =>
    have hne := (mem_edgeFinset.mp he).ne
    rw [endpoints_pair _ v w hne]
    have hout := Sym2.out_fst_mem (s(v,w) : Sym2 U)
    rw [Sym2.mem_iff] at hout
    rcases hout with hout | hout <;> cases hv : c v <;> cases hw : c w <;>
      simp [hout,hv,hw,increment,selected,hx]

/-- Constant term of the normalized polynomial. The formula permits any
finite core graph, including one with isolated vertices. -/
theorem normalized_zero (T : SimpleGraph U) (p : L → U) (x z : F) (hx : x ≠ 0) :
    eval 0 (normalized T p x z) = (x⁻¹)^T.edgeFinset.card *
      ∏ v, (1 - x⁻¹*x^(T.degree v)*z^(leafCount p v)) := by
  let localFactor := fun (v : U) (k : Bool) => mass x k * (selected x k)^(T.degree v) *
    (selected z k)^(leafCount p v)
  have hf (v : U) : (∑ k, localFactor v k) = 1 - x⁻¹*x^(T.degree v)*z^(leafCount p v) := by
    simp [localFactor,mass,selected,Fintype.sum_bool]; ring
  simp_rw [← hf]
  rw [Fintype.prod_sum, mul_sum]
  unfold normalized
  rw [eval_finset_sum]
  apply sum_congr rfl
  intro c _
  have he : (∏ e ∈ T.edgeFinset,
      eval 0 (1 + if (e.map c).IsDiag then increment x z (c e.out.1) else 0)) =
      x⁻¹^T.edgeFinset.card * ∏ v, (selected x (c v))^(T.degree v) := by
    calc
      _ = ∏ e ∈ T.edgeFinset, (x⁻¹ * endpoints (fun v => selected x (c v)) e) :=
        prod_congr rfl (fun e hg => edge_zero T c x z hx e hg)
      _ = _ := by rw [prod_mul_distrib, prod_const, endpoint_product]
  have hl := (prod_fiberwise_of_maps_to' (s := univ) (t := univ) (g := p)
    (fun _ _ => mem_univ _) (fun v => selected z (c v))).symm
  simp only [eval_mul, eval_prod, activity, eval_C, he, hl, localFactor, prod_mul_distrib, leafCount, prod_const]
  ring

variable {V W : Type*} [Fintype V] [Fintype W]

private theorem degree_sum (T : SimpleGraph U) (v : U) :
    (∑ w : U, if T.Adj v w then 1 else 0) = T.degree v := by
  rw [← Finset.card_filter, ← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

private theorem degree_core (T : SimpleGraph U) (p : L → U) (v : U) :
    (attachLeaves T p).degree (.inl v) = T.degree v + leafCount p v := by
  rw [←degree_sum, Fintype.sum_sum_type, ←degree_sum T v, leafCount, Finset.card_filter]
  change _ + (∑ l : L, if v = p l then 1 else 0) = _ + _
  congr 1
  exact sum_congr rfl (fun l _ => by simp [eq_comm])

private theorem core_lower (G : SimpleGraph V) (g : G.IsTree) (ng : 2 < Fintype.card V)
    (u : CoreVertices G) :
    2 ≤ (prunedGraph G).degree u + leafCount (originalParent G g.isConnected ng) u := by
  let e := pruningIso G g.isConnected ng
  have he := Fintype.card_congr (e.mapNeighborSet (.inl u))
  simp only [card_neighborSet_eq_degree] at he
  change (attachLeaves (prunedGraph G) (originalParent G g.isConnected ng)).degree (.inl u) =
    G.degree u.val at he
  rw [← degree_core, he]
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : 0 < G.degree u.val := by
    obtain ⟨v,hv⟩ := exists_ne u.val
    obtain ⟨w⟩ := g.isConnected.preconnected u.val v
    cases w with
    | nil => exact False.elim (hv rfl)
    | cons ha _ => exact (G.degree_pos_iff_exists_adj _).mpr ⟨_,ha⟩
  have hone : G.degree u.val ≠ 1 := by
    intro h
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp (show (G.neighborFinset u.val).card = 1 from h)
    apply u.property
    refine ⟨w,(G.mem_neighborFinset _ _).mp (hw ▸ mem_singleton_self _),?_⟩
    intro z hz
    exact mem_singleton.mp (hw ▸ (G.mem_neighborFinset _ _).mpr hz)
  omega

private def numbers (T : SimpleGraph U) (p : L → U) (n : ℕ) : Multiset ℕ :=
  univ.val.map fun v => T.degree v + (n+1)*leafCount p v - 2

private abbrev RF := RatFunc ℚ

private theorem normalized_radix (T : SimpleGraph U) (p : L → U) (n : ℕ)
    (hlarge : ∀ v, 2 ≤ T.degree v + leafCount p v) :
    eval 0 (normalized T p (RatFunc.X : RF) (RatFunc.X^(n+1))) =
      (RatFunc.X⁻¹ : RF)^T.edgeFinset.card *
      algebraMap ℚ[X] RF (Types.binomialProduct (numbers T p n)) := by
  let x := (RatFunc.X : RF)
  rw [normalized_zero _ _ _ _ RatFunc.X_ne_zero]
  congr 1
  unfold numbers Types.binomialProduct
  simp only [map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub, map_one,
    map_pow,RatFunc.algebraMap_X]
  change (∏ v : U, (1-x⁻¹*x^(T.degree v)*(x^(n+1))^(leafCount p v))) =
    ∏ v : U, (1-x^(T.degree v + (n+1)*leafCount p v - 2 + 1))
  apply prod_congr rfl
  intro v _
  have hpos : 2 ≤ T.degree v + (n+1)*leafCount p v := by
    rw [Nat.add_mul]; have h := hlarge v; omega
  have hpow : x⁻¹*x^(T.degree v)*(x^(n+1))^(leafCount p v) =
      x^(T.degree v + (n+1)*leafCount p v-2+1) := by
    have hx : x ≠ 0 := RatFunc.X_ne_zero
    calc
      _ = x⁻¹*x^(T.degree v + (n+1)*leafCount p v) := by rw [mul_assoc, ← pow_mul, ← pow_add]
      _ = x⁻¹*x^((T.degree v+(n+1)*leafCount p v-2+1)+1) := by congr 2; omega
      _ = _ := by rw [pow_succ]; field_simp
  rw [hpow]

private theorem map_binomial_ne_zero (s : Multiset ℕ) :
    algebraMap ℚ[X] RF (Types.binomialProduct s) ≠ 0 := by
  apply RatFunc.algebraMap_ne_zero
  intro h
  have h0 := Types.product_constant s
  simp [h] at h0

/-- Equal monomial-shifted polynomials with nonzero constant terms have
the same shift and equal unshifted polynomials. -/
private theorem strip_shift (p q : F[X]) (i j : ℕ) (hp : p.coeff 0 ≠ 0) (hq : q.coeff 0 ≠ 0)
    (h : X^i*p = X^j*q) : i = j ∧ p = q := by
  have noLt (f g : F[X]) (a b : ℕ) (hf : f.coeff 0 ≠ 0) (he : X^a*f = X^b*g) : ¬ a < b := by
    intro hab
    have hc := congrArg (fun r : F[X] => r.coeff a) he
    simp only [coeff_X_pow_mul', le_refl, if_true, Nat.sub_self, not_le_of_gt hab, if_false] at hc
    exact hf hc
  have hij : i = j := by have := noLt p q i j hp h; have := noLt q p j i hq h.symm; omega
  subst j
  exact ⟨rfl,mul_left_cancel₀ (pow_ne_zero i X_ne_zero) h⟩

private theorem actual_spin (G : SimpleGraph V) [Fintype G.edgeSet] (g : G.IsTree) (ng : 2 < Fintype.card V)
    (x z : F) (hx : x ≠ 0) : spinEval G (activity x) (increment x z) =
      X^(Fintype.card (OriginalLeaves G)) * normalized (prunedGraph G) (originalParent G g.isConnected ng) x z := by
  let e := pruningIso G g.isConnected ng
  have ht : (attachLeaves (prunedGraph G) (originalParent G g.isConnected ng)).IsTree :=
    ⟨e.connected_iff.mpr g.isConnected, fun _ w hw =>
      g.IsAcyclic (w.map e.toHom) ((Walk.map_isCycle_iff_of_injective e.injective).mpr hw)⟩
  exact (spinEval_eq_of_ordinaryCSFEq ht g (ordinaryCSFEq_of_iso e) _ _).symm.trans
    (spin_normalization _ _ _ _ hx)

private theorem decode (T : SimpleGraph U) (p : L → U) (n : ℕ) (hu : Fintype.card U ≤ n)
    (hlarge : ∀ v, 2 ≤ T.degree v + leafCount p v) :
    (numbers T p n).map (fun e => ((e+2)%(n+1),(e+2)/(n+1))) =
      univ.val.map (fun v => (T.degree v, leafCount p v)) := by
  rw [numbers, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro v _
  have hd : T.degree v < n+1 := by
    have := card_le_univ (T.neighborFinset v)
    rw [card_neighborFinset_eq_degree] at this
    omega
  have hh : 2 ≤ T.degree v + (n+1)*leafCount p v := by
    rw [Nat.add_mul]; have h := hlarge v; omega
  simp [Function.comp_def,Nat.sub_add_cancel hh,Nat.mod_eq_of_lt hd,Nat.div_eq_of_lt hd,
    Nat.add_mul_div_right, Nat.add_mul_div_left, Nat.succ_pos]

/-- Actual degree in the nonleaf-induced core together with the number of
adjacent original leaves. -/
def degreeLeaves (G : SimpleGraph V) (g : G.IsTree) (ng : 2 < Fintype.card V) : Multiset (ℕ × ℕ) :=
  univ.val.map (fun v => ((prunedGraph G).degree v, leafCount (originalParent G g.isConnected ng) v))

private theorem strip_rational_shifts (s t : Multiset ℕ) (i j : ℕ)
    (h : (RatFunc.X⁻¹ : RF)^i * algebraMap ℚ[X] RF (Types.binomialProduct s) =
      (RatFunc.X⁻¹ : RF)^j * algebraMap ℚ[X] RF (Types.binomialProduct t)) : i = j ∧ s = t := by
  let x := (RatFunc.X : RF)
  let incl := algebraMap ℚ[X] RF
  let f := Types.binomialProduct s
  let k := Types.binomialProduct t
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have inv (v : RF) (b : ℕ) : v / x^b = x⁻¹^b*v := by rw [div_eq_mul_inv,inv_pow,mul_comm]
  have hdiv : incl f / x^i = incl k / x^j := (inv _ _).trans (h.trans (inv _ _).symm)
  have cross := (div_eq_div_iff (pow_ne_zero _ hx) (pow_ne_zero _ hx)).mp hdiv
  have hpoly : f*X^j = k*X^i := RatFunc.algebraMap_injective ℚ
    (by simpa only [map_mul, map_pow, RatFunc.algebraMap_X] using cross)
  rw [mul_comm f, mul_comm k] at hpoly
  obtain ⟨hed,hfk⟩ := strip_shift f k j i
    (by rw [Types.product_constant]; norm_num) (by rw [Types.product_constant]; norm_num) hpoly
  exact ⟨hed.symm,Types.binomialProduct_injective hfk⟩

/-- For any two finite unrooted trees on at least three vertices, ordinary
CSF equality determines the original leaf count, the core edge count, and
the entire multiset of joint core-degree and leaf-adjacency observations. -/
theorem degreeLeaves_of_ordinaryCSFEq (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype G.edgeSet] [Fintype H.edgeSet] (g : G.IsTree) (h : H.IsTree)
    (ng : 2 < Fintype.card V) (nh : 2 < Fintype.card W) (hx : OrdinaryCSFEq G H) :
    Fintype.card (OriginalLeaves G) = Fintype.card (OriginalLeaves H) ∧
    (prunedGraph G).edgeFinset.card = (prunedGraph H).edgeFinset.card ∧
    degreeLeaves G g ng = degreeLeaves H h nh := by
  let T := prunedGraph G
  let S := prunedGraph H
  let p := originalParent G g.isConnected ng
  let q := originalParent H h.isConnected nh
  let n := Fintype.card (CoreVertices G) + Fintype.card (CoreVertices H)
  let x := (RatFunc.X : RF)
  let z := x^(n+1)
  have nx : x ≠ 0 := RatFunc.X_ne_zero
  let A := normalized T p x z
  let B := normalized S q x z
  let f := Types.binomialProduct (numbers T p n)
  let k := Types.binomialProduct (numbers S q n)
  let incl := algebraMap ℚ[X] RF
  have eA : eval 0 A = x⁻¹^T.edgeFinset.card * incl f := normalized_radix T p n (core_lower G g ng)
  have eB : eval 0 B = x⁻¹^S.edgeFinset.card * incl k := normalized_radix S q n (core_lower H h nh)
  have nzA : A.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eA]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero nx)) (map_binomial_ne_zero _)
  have nzB : B.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eB]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero nx)) (map_binomial_ne_zero _)
  have hspin := (actual_spin G g ng x z nx).symm.trans
    ((spinEval_eq_of_ordinaryCSFEq g h hx (activity x) (increment x z)).trans (actual_spin H h nh x z nx))
  obtain ⟨hL,hab⟩ := strip_shift A B _ _ nzA nzB hspin
  have hfield := eA.symm.trans ((congrArg (eval 0) hab).trans eB)
  obtain ⟨hed,hnum⟩ := strip_rational_shifts (numbers T p n) (numbers S q n)
    T.edgeFinset.card S.edgeFinset.card hfield
  refine ⟨hL,hed,?_⟩
  have hd := congrArg (Multiset.map (fun e : ℕ => ((e+2)%(n+1),(e+2)/(n+1)))) hnum
  rw [decode T p n (by dsimp [n]; omega) (core_lower G g ng),
    decode S q n (by dsimp [n]; omega) (core_lower H h nh)] at hd
  exact hd

/-- The paper's joint type is core excess degree and vertex weight, which
is one plus the number of adjacent original leaves. -/
def jointTypes (G : SimpleGraph V) (g : G.IsTree) (ng : 2 < Fintype.card V) : Multiset (ℕ × ℕ) :=
  (degreeLeaves G g ng).map fun v => (v.1-1, v.2+1)

theorem jointTypes_of_ordinaryCSFEq (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype G.edgeSet] [Fintype H.edgeSet] (g : G.IsTree) (h : H.IsTree)
    (ng : 2 < Fintype.card V) (nh : 2 < Fintype.card W) (hx : OrdinaryCSFEq G H) :
    jointTypes G g ng = jointTypes H h nh :=
  congrArg (Multiset.map (fun v : ℕ × ℕ => (v.1-1,v.2+1))) (degreeLeaves_of_ordinaryCSFEq G H g h ng nh hx).2.2

end
end DiameterSix.CoreTypesGraph
