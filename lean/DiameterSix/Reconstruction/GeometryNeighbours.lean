import DiameterSix.Reconstruction.GeometryOneBare

/-! The type multiset of the neighbours of a sole bare vertex follows from
the actual unrooted first coefficient. The two rational variables encode
leaf weight and core degree independently. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph Graph Assembly LevelsMarkings LevelsSteiner CoreTypesGraph
noncomputable section

private theorem split_vertex {V R : Type*} [Fintype V] [AddCommMonoid R] (b : V) (f : V → R) :
    ∑ u, f u = f b + ∑ u : {u // u ≠ b}, f u := by
  rw [←add_sum_erase _ _ (mem_univ b)]
  congr 1
  exact sum_subtype _ (fun u => by simp) f

private theorem bare_eq_zero_iff {V : Type*} [Fintype V] {n : V → ℕ} {b : V}
    (sole : bareVertices n = {b}) (u : V) : n u = 0 ↔ u = b := by
  have hs : u ∈ bareVertices n ↔ u = b := by rw [sole,mem_singleton]
  simpa only [bareVertices,mem_filter,mem_univ,true_and] using hs

private theorem sum_at_neighbours {V R : Type*} [Fintype V] [AddCommMonoid R] (G : SimpleGraph V)
    (b : V) (f : V → R) :
    (∑ i ∈ bareNeighbours G b, f i.val) = ∑ v ∈ G.neighborFinset b, f v := by
  rw [bareNeighbours,sum_filter]
  let g (v : V) := if G.Adj b v then f v else 0
  change (∑ i : {u // u ≠ b}, g i.val) = _
  have hb : g b = 0 := by simp [g]
  have hs := split_vertex b g
  rw [hb,zero_add] at hs
  rw [←hs]
  change (∑ v, if G.Adj b v then f v else 0) = _
  rw [←sum_filter]
  congr 1
  ext v; simp

private theorem pruned_degree_pos {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (s : Levels A B C) (hd : s.graph.diam = 6) (v : CoreVertices s.graph) :
    0 < (prunedGraph s.graph).degree v := by
  obtain ⟨o|c,rfl⟩ := (coreEquiv s hd).surjective v
  · rw [prunedDegree]
    exact zero_lt_one.trans (coreDegree_pivot _ hd o)
  · rw [prunedDegree,coreDegree_cluster]
    decide

private theorem sum_weights_of_hist {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (n : V → ℕ) (m : W → ℕ)
    (h : univ.val.map (fun v => (G.degree v,n v)) = univ.val.map (fun v => (H.degree v,m v))) (x y : ℚ) :
    (∑ v, jointWeight G n x y v) = ∑ v, jointWeight H m x y v := by
  have e := congrArg (fun L : Multiset (ℕ × ℕ) =>
    (L.map (fun r => x^(r.2+1)*y^(r.1-1))).sum) h
  simpa only [jointWeight,Finset.sum,Multiset.map_map,Function.comp_def] using e

theorem degree_of_sole {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (n : V → ℕ) (m : W → ℕ) (b : V) (c : W)
    (hb : bareVertices n = {b}) (hc : bareVertices m = {c})
    (hist : univ.val.map (fun v => (G.degree v,n v)) = univ.val.map (fun v => (H.degree v,m v))) :
    G.degree b = H.degree c := by
  have h : (G.degree b,0) ∈ univ.val.map (fun v => (G.degree v,n v)) :=
    Multiset.mem_map.mpr ⟨b,by simp,Prod.ext rfl ((bare_eq_zero_iff hb b).mpr rfl)⟩
  rw [hist] at h
  obtain ⟨v,_,he⟩ := Multiset.mem_map.mp h
  have hvc := (bare_eq_zero_iff hc v).mp (congrArg Prod.snd he)
  subst c
  exact (congrArg Prod.fst he).symm

private theorem cancel_measure {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (b : V) (c : W) (f : V → ℚ) (g : W → ℚ) (a : ℕ) {y z : ℚ}
    (hy : y ≠ 0) (hy₁ : y ≠ 1) (hz : z ≠ 0)
    (total : (∑ u : {u // u ≠ b}, f u.val) = ∑ v : {v // v ≠ c}, g v.val)
    (obs : BareNeighbours.oneRed (bareNeighbours G b) (fun u => f u.val) a y z =
      BareNeighbours.oneRed (bareNeighbours H c) (fun u => g u.val) a y z) :
    (∑ u ∈ G.neighborFinset b, f u) = ∑ v ∈ H.neighborFinset c, g v :=
  (sum_at_neighbours G b f).symm.trans
    ((BareNeighbours.neighbour_sum_of_oneRed _ _ _ _ _ hy hy₁ hz total obs).trans (sum_at_neighbours H c g))

variable {A B C A' B' C' : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C']

/-- Equality of the weighted neighbour sums in two free rational parameters.
The coefficient and all scalar factors are derived from ordinary colourings. -/
theorem sole_neighbour_measure (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph)
    (b : CoreVertices s.graph) (c : CoreVertices t.graph)
    (hb : bareVertices (leafCount (levelParent s hd)) = {b})
    (hc : bareVertices (leafCount (levelParent t he)) = {c})
    (x y : ℚ) (hx₁ : x ≠ 1) (hy : y ≠ 0) (hy₁ : y ≠ 1) (hxy : x ≠ y) :
    (∑ u ∈ (prunedGraph s.graph).neighborFinset b, jointWeight (prunedGraph s.graph)
      (leafCount (levelParent s hd)) x y u) =
    ∑ v ∈ (prunedGraph t.graph).neighborFinset c, jointWeight (prunedGraph t.graph)
      (leafCount (levelParent t he)) x y v := by
  let G := prunedGraph s.graph
  let H := prunedGraph t.graph
  let n := leafCount (levelParent s hd)
  let m := leafCount (levelParent t he)
  have obs := firstMarks_of_ordinaryCSFEq s.graph t.graph (levels_is_tree s) (levels_is_tree t)
    (card_gt_two s hd) (card_gt_two t he) hx x y hx₁ hy hy₁ hxy
  rw [sole_bare_firstMarks G _ b hb (pruned_degree_pos s hd) x y hy,
    sole_bare_firstMarks H _ c hc (pruned_degree_pos t he) x y hy] at obs
  obtain ⟨_,edges,hist⟩ := degreeLeaves_of_ordinaryCSFEq s.graph t.graph
    (levels_is_tree s) (levels_is_tree t) (card_gt_two s hd) (card_gt_two t he) hx
  change univ.val.map (fun v => (G.degree v,n v)) = univ.val.map (fun v => (H.degree v,m v)) at hist
  have hN := congrArg Multiset.card hist
  simp only [Multiset.card_map, ←Finset.card_def,card_univ] at hN
  have B : blueBackground G y = blueBackground H y := by
    unfold blueBackground
    rw [hN]
    exact congrArg (fun a : ℕ => y^_ * (y⁻¹)^a) edges
  have nz : blueBackground H y ≠ 0 := mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ (inv_ne_zero hy))
  rw [B] at obs
  have d := degree_of_sole G H n m b c hb hc hist
  have bareweight : jointWeight G n x y b = jointWeight H m x y c := by
    simp [jointWeight,d,(bare_eq_zero_iff hb b).mpr rfl,(bare_eq_zero_iff hc c).mpr rfl,n,m]
  have total := sum_weights_of_hist G H n m hist x y
  rw [split_vertex b,split_vertex c,bareweight,add_right_inj] at total
  have same := mul_left_cancel₀ nz obs
  rw [d,add_right_inj] at same
  have hg : (x-y)/(1-x) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hx₁.symm)
  exact cancel_measure G H b c (jointWeight G n x y) (jointWeight H m x y) (H.degree c-1) hy hy₁ hg total same

private def encode (L : Multiset (ℕ × ℕ)) : Polynomial (Polynomial ℚ) :=
  (L.map fun r => Polynomial.monomial r.1 ((Polynomial.X : Polynomial ℚ)^r.2)).sum

private theorem eval_encode (L : Multiset (ℕ × ℕ)) (x y : ℚ) :
    ((encode L).map (Polynomial.evalRingHom y)).eval x = (L.map (fun r => x^r.1*y^r.2)).sum := by
  induction L using Multiset.induction_on with
  | empty => simp [encode]
  | cons a L ih =>
    simp only [encode,Multiset.map_cons,Multiset.sum_cons,Polynomial.map_add,Polynomial.eval_add] at *
    rw [ih]
    simp [Polynomial.map_monomial,mul_comm]

private theorem coeff_encode (L : Multiset (ℕ × ℕ)) (a d : ℕ) :
    ((encode L).coeff a).coeff d = L.count (a,d) := by
  induction L using Multiset.induction_on with
  | empty => simp [encode]
  | cons r L ih =>
    rcases r with ⟨h,k⟩
    simp only [encode,Multiset.map_cons,Multiset.sum_cons,Polynomial.coeff_add] at *
    by_cases hh : h=a <;> by_cases hk : k=d <;>
      simp_all [Polynomial.coeff_monomial,Polynomial.coeff_X_pow,Multiset.count_cons,add_comm,eq_comm]

private theorem eval_except {p q : Polynomial ℚ} (r s : ℚ)
    (h : ∀ x, x ≠ r → x ≠ s → p.eval x = q.eval x) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.finite_singleton s).insert r).infinite_compl.mono
  intro x hx
  simp only [Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hx
  exact h x hx.1 hx.2

/-- Two independent moments identify the joint neighbour types with all multiplicities. -/
theorem joint_moments_injective (L M : Multiset (ℕ × ℕ))
    (h : ∀ x y : ℚ, x ≠ 1 → y ≠ 0 → y ≠ 1 → x ≠ y →
      (L.map (fun r => x^r.1*y^r.2)).sum = (M.map (fun r => x^r.1*y^r.2)).sum) :
    L = M := by
  have he (y : ℚ) (hy : y ≠ 0) (h₁ : y ≠ 1) :
      (encode L).map (Polynomial.evalRingHom y) = (encode M).map (Polynomial.evalRingHom y) := by
    apply eval_except 1 y
    intro x hx hy'
    rw [eval_encode,eval_encode]
    exact h x y hx hy h₁ hy'
  have same : encode L = encode M := by
    apply Polynomial.ext
    intro a
    apply eval_except 0 1
    intro y hy h₁
    have hh := congrArg (fun p : Polynomial ℚ => p.coeff a) (he y hy h₁)
    simpa only [Polynomial.coeff_map,Polynomial.coe_evalRingHom] using hh
  ext r
  rcases r with ⟨a,d⟩
  have hh := congrArg (fun p : Polynomial (Polynomial ℚ) => (p.coeff a).coeff d) same
  simp only [coeff_encode] at hh
  exact_mod_cast hh

def neighbourTypes {V : Type*} [Fintype V] (G : SimpleGraph V) (n : V → ℕ) (b : V) : Multiset (ℕ × ℕ) :=
  (G.neighborFinset b).val.map fun v => (n v+1,G.degree v-1)

theorem sole_neighbourTypes (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph)
    (b : CoreVertices s.graph) (c : CoreVertices t.graph)
    (hb : bareVertices (leafCount (levelParent s hd)) = {b})
    (hc : bareVertices (leafCount (levelParent t he)) = {c}) :
    neighbourTypes (prunedGraph s.graph) (leafCount (levelParent s hd)) b =
      neighbourTypes (prunedGraph t.graph) (leafCount (levelParent t he)) c := by
  apply joint_moments_injective
  intro x y hx₁ hy hy₁ hxy
  simpa only [neighbourTypes,Finset.sum,jointWeight,Multiset.map_map,Function.comp_def] using
    sole_neighbour_measure s t hd he hx b c hb hc x y hx₁ hy hy₁ hxy

end
end DiameterSix.Geometry
