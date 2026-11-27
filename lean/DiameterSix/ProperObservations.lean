import DiameterSix.Proper
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation

/-! The singleton and pair layers of the centre-split independent polynomial. -/

noncomputable section

namespace DiameterSix.Proper

open Polynomial DiameterSix.Factorization
open scoped Polynomial

private def poolAt {R : Type*} [CommSemiring R] (s : Multiset ℕ) (t x : R) :=
  (s.map (fun q => 1 + t * x^q)).prod

def Data.independentAt {R : Type*} [CommSemiring R] (s : Data) (t x y : R) :=
  poolAt s.centerPool t x *
    (s.wings.map (fun w => poolAt w.clusterOrders t x + t * x^w.weight * y^w.clusterOrders.card)).prod +
    t * x^s.centerWeight * y^s.centerDegree * poolAt s.wingPool t x

/-- Variables zero, one and two mark independent-set size, weight and excess. -/
def Data.independentPolynomial (s : Data) : MvPolynomial (Fin 3) ℕ :=
  s.independentAt (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

private theorem map_poolAt {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (s : Multiset ℕ) (t x : R) : f (poolAt s t x) = poolAt s (f t) (f x) := by
  simp only [poolAt, map_multiset_prod, Multiset.map_map, Function.comp_def,
    map_add, map_one, map_mul, map_pow]

theorem map_independentAt {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (s : Data) (t x y : R) : f (s.independentAt t x y) = s.independentAt (f t) (f x) (f y) := by
  simp only [Data.independentAt, map_multiset_prod, Multiset.map_map, Function.comp_def,
    map_add, map_mul, map_pow, map_poolAt]

private theorem specialize {R : Type*} [CommSemiring R] {s s' : Data}
    (h : s.independentPolynomial = s'.independentPolynomial) (t x y : R) :
    s.independentAt t x y = s'.independentAt t x y := by
  let f := MvPolynomial.eval₂Hom (Nat.castRingHom R) ![t,x,y]
  have he (i : Fin 3) : f (MvPolynomial.X i) = ![t,x,y] i := MvPolynomial.eval₂_X _ _ _
  simpa only [Data.independentPolynomial, map_independentAt, he, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] using congrArg f h

private theorem pool_rat (m : Multiset ℕ) :
    poolAt m (X : Polynomial K) (C RatFunc.X) = poolPolynomial m := by
  induction m using Multiset.induction_on with
  | empty => simp [poolAt, poolPolynomial]
  | cons q m ih =>
    have h : (X : Polynomial K) * (C RatFunc.X)^q = monomial 1 (RatFunc.X^q) := by
      rw [← map_pow, mul_comm, C_mul_X_eq_monomial]
    simpa only [poolAt, Multiset.map_cons, Multiset.prod_cons, h, poolPolynomial] using
      congrArg (fun v => (1 + monomial 1 (RatFunc.X ^ q)) * v) ih

private theorem specializedProper (s : Data) :
    s.independentAt (C X) (C (C (RatFunc.X : K))) X = s.independent := by
  have pool (m : Multiset ℕ) :
      poolAt m (C X) (C (C (RatFunc.X : K))) = C (poolPolynomial m) := by
    rw [← map_poolAt C, pool_rat]
  simp only [Data.independentAt, pool, Data.independent, WingData.factor, wing,
    map_mul, map_pow]
  ring

def Data.types (p : Data) : Multiset (ℕ × ℕ) :=
  p.hubs + p.totalPool.map (fun q => (0,q))

private theorem productFirst {R α : Type*} [CommRing R] (s : Multiset α) (f : α → R[X])
    (h₀ : ∀ a ∈ s, (f a).coeff 0 = 1) :
    (s.map f).prod.coeff 0 = 1 ∧ (s.map f).prod.coeff 1 = (s.map (fun a => (f a).coeff 1)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons a s ih =>
    have hh := h₀ a (Multiset.mem_cons_self a s)
    obtain ⟨h0,h1⟩ := ih (fun b hb => h₀ b (Multiset.mem_cons_of_mem hb))
    simp [mul_coeff_zero, mul_coeff_one, hh, h0, h1, add_comm]

private theorem pool01 {R : Type*} [CommRing R] (s : Multiset ℕ) (x : R) :
    (poolAt s X (C x)).coeff 0 = 1 ∧
    (poolAt s X (C x)).coeff 1 = (s.map (fun q => x^q)).sum := by
  have term (q : ℕ) : (X : R[X]) * (C x)^q = monomial 1 (x^q) := by
    rw [← map_pow, mul_comm, C_mul_X_eq_monomial]
  have h := productFirst s (fun q => 1 + X * (C x)^q) (by
    intro q _
    simp only [term, coeff_add, coeff_one_zero, coeff_monomial, if_neg (by decide : (1:ℕ) ≠ 0)]
    simp)
  simpa [poolAt, term, coeff_monomial, coeff_one] using h

private theorem monomialTag {R : Type*} [CommRing R] (x y : R) (w k : ℕ) :
    (X : R[X]) * (C x)^w * (C y)^k = monomial 1 (x^w*y^k) := by
  rw [← map_pow, ← map_pow, mul_assoc, ← map_mul, mul_comm, C_mul_X_eq_monomial]

private theorem singletonRow {R : Type*} [CommRing R] (s : Data) (x y : R) :
    (s.independentAt X (C x) (C y)).coeff 1 =
    (s.types.map (fun v => x^v.2 * y^v.1)).sum := by
  let f (w : WingData) := poolAt w.clusterOrders X (C x) + monomial 1 (x^w.weight*y^w.clusterOrders.card)
  have h0 (w : WingData) : (f w).coeff 0 = 1 := by
    simp [f, coeff_monomial, (pool01 w.clusterOrders x).1]
  have h1 (w : WingData) : (f w).coeff 1 = (w.clusterOrders.map (fun q => x^q)).sum +
      x^w.weight*y^w.clusterOrders.card := by
    simp [f, coeff_monomial, (pool01 w.clusterOrders x).2]
  obtain ⟨hprod0,hprod1⟩ := productFirst s.wings f (fun a _ => h0 a)
  simp only [h1] at hprod1
  simp only [Data.independentAt, monomialTag]
  change ((poolAt s.centerPool X (C x))*(s.wings.map f).prod +
    monomial 1 (x^s.centerWeight*y^s.centerDegree) * poolAt s.wingPool X (C x)).coeff 1 = _
  simp only [coeff_add, mul_coeff_one, (pool01 _ _).1, (pool01 _ _).2, hprod0, hprod1,
    coeff_monomial, if_pos rfl, Nat.reduceEqDiff, if_false, zero_mul, zero_add, one_mul, mul_one,
    Multiset.sum_map_add, Data.types, Data.hubs, Data.totalPool, Data.wingPool, Multiset.map_add,
    Multiset.map_cons, Multiset.sum_add, Multiset.sum_cons, Multiset.map_map, Function.comp_def,
    pow_zero, Multiset.map_bind, Multiset.sum_bind]
  abel

private theorem typesSum_injective : Function.Injective (fun s : Multiset (ℕ × ℕ) =>
    (s.map (fun v => (C (X : Polynomial ℚ))^v.2 * (X : Polynomial (Polynomial ℚ))^v.1)).sum) := by
  intro s t h
  have hc (l : Multiset (ℕ × ℕ)) (i j : ℕ) :
      (((l.map (fun v => (C (X : Polynomial ℚ))^v.2 * (X : Polynomial (Polynomial ℚ))^v.1)).sum
        ).coeff i).coeff j = (l.count (i,j):ℚ) := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a l ih =>
      rcases a with ⟨k,w⟩
      simp only [Multiset.map_cons, Multiset.sum_cons, coeff_add, ← map_pow, coeff_C_mul_X_pow, ih,
        Multiset.count_cons, Prod.mk.injEq]
      by_cases hi : i = k <;> by_cases hj : j = w <;> simp_all [coeff_X_pow,add_comm]
  apply Multiset.ext.mpr
  rintro ⟨i,j⟩
  have he := congrArg (fun p : Polynomial (Polynomial ℚ) => (p.coeff i).coeff j) h
  simp only [hc] at he
  exact_mod_cast he

/-- The singleton layer recovers the entire joint type multiset, including the
leaves of the skeleton (excess zero). -/
theorem types_of_independentPolynomial {s t : Data} (h : s.independentPolynomial = t.independentPolynomial) :
    s.types = t.types := by
  have he := congrArg (fun f : Polynomial (Polynomial (Polynomial ℚ)) => f.coeff 1)
    (specialize h X (C (C (X : Polynomial ℚ))) (C X))
  exact typesSum_injective (by simpa only [singletonRow] using he)

private theorem hubs_pos (s : Data) (a : ℕ×ℕ) (ha : a ∈ s.hubs) : 0 < a.1 := by
  rw [Data.hubs, Multiset.mem_cons] at ha
  rcases ha with rfl | ha
  · dsimp [Data.centerDegree]
    have := s.many
    omega
  · obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp ha
    exact w.nonempty

private theorem separateTypes {s t : Data} (h : s.types = t.types) :
    s.hubs = t.hubs ∧ s.totalPool = t.totalPool := by
  classical
  have hp (p : Data) : p.types.filter (fun v => 0 < v.1) = p.hubs := by
    rw [Data.types, Multiset.filter_add, Multiset.filter_eq_self.mpr (hubs_pos p)]
    simp [Multiset.filter_map, Multiset.filter_eq_nil]
  have hh := (hp s).symm.trans ((congrArg (Multiset.filter (fun v : ℕ×ℕ => 0 < v.1)) h).trans (hp t))
  refine ⟨hh, ?_⟩
  simp only [Data.types, hh, add_right_inj] at h
  exact Multiset.map_injective (fun _ _ hq => congrArg Prod.snd hq) h

private abbrev YR := Polynomial ℚ
private abbrev TR := Polynomial YR
private def term (k : ℕ) : TR := (1+X)^k
private def tag (k : ℕ) : TR := monomial 1 (X^k)
private def freeWing (w : WingData) : TR := term w.clusterOrders.card + tag w.clusterOrders.card
private def allWing (w : WingData) : TR := term w.clusterOrders.card * (1+tag w.clusterOrders.card)

private theorem term01 (k : ℕ) : (term k).coeff 0 = 1 ∧ (term k).coeff 1 = k := by
  induction k with
  | zero => simp [term, coeff_one]
  | succ k ih =>
    rw [show term (k+1) = term k * (1+X) by simp [term, pow_succ], mul_coeff_zero, mul_coeff_one]
    simp [ih, coeff_one, add_comm]

private theorem poolAtOne (s : Multiset ℕ) : poolAt s (X : TR) 1 = term s.card := by
  simp [poolAt, term, Multiset.map_const]

private theorem coeffTwo {R : Type*} [CommRing R] (f g : R[X]) :
    (f*g).coeff 2 = f.coeff 0*g.coeff 2 + f.coeff 1*g.coeff 1 + f.coeff 2*g.coeff 0 := by
  rw [coeff_mul]
  have hi : Finset.antidiagonal (2:ℕ) = {(0,2),(1,1),(2,0)} := by decide
  rw [hi, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem tag_coeff (k i : ℕ) : (tag k).coeff i = if i=1 then X^k else 0 := by
  simp [tag, coeff_monomial, eq_comm]

private theorem wing0 (w : WingData) :
    (allWing w).coeff 0 = 1 ∧ (freeWing w).coeff 0 = 1 := by
  simp [allWing, freeWing, mul_coeff_zero, (term01 _).1, tag_coeff]

private theorem wing1 (w : WingData) :
    (allWing w).coeff 1 = (w.clusterOrders.card : YR) + X^w.clusterOrders.card ∧
    (freeWing w).coeff 1 = (w.clusterOrders.card : YR) + X^w.clusterOrders.card := by
  simp [allWing, freeWing, mul_coeff_one, (term01 _).1, (term01 _).2, tag_coeff, coeff_one, add_comm]

private theorem wing2 (w : WingData) :
    (allWing w).coeff 2 - (freeWing w).coeff 2 = (w.clusterOrders.card : YR)*X^w.clusterOrders.card := by
  simp [allWing, freeWing, coeffTwo, (term01 _).1, (term01 _).2, tag_coeff, coeff_one]

private def edgeLeafSum (s : Multiset WingData) : YR :=
  (s.map (fun w => (w.clusterOrders.card : YR)*X^w.clusterOrders.card)).sum
private def wingPowers (s : Multiset WingData) : YR :=
  (s.map (fun w => (X : YR)^w.clusterOrders.card)).sum

private theorem wingSumFirst (s : Multiset WingData) :
    ((s.map allWing).prod).coeff 0 = 1 ∧ ((s.map freeWing).prod).coeff 0 = 1 ∧
    ((s.map allWing).prod).coeff 1 = (wingDegreeSum s : YR) + wingPowers s ∧
    ((s.map freeWing).prod).coeff 1 = (wingDegreeSum s : YR) + wingPowers s := by
  have hs : (s.map (fun w => (w.clusterOrders.card : YR) + X^w.clusterOrders.card)).sum =
      (wingDegreeSum s : YR) + wingPowers s := by
    induction s using Multiset.induction_on with
    | empty => simp [wingDegreeSum, wingPowers]
    | cons w s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, wingDegreeSum, wingPowers, Nat.cast_add]
      abel
  have ha := productFirst s allWing (fun w _ => (wing0 w).1)
  have hf := productFirst s freeWing (fun w _ => (wing0 w).2)
  simp only [(wing1 _).1, (wing1 _).2, hs] at ha hf
  exact ⟨ha.1, hf.1, ha.2, hf.2⟩

private theorem wingSumSecond (s : Multiset WingData) :
    (s.map allWing).prod.coeff 2 - (s.map freeWing).prod.coeff 2 = edgeLeafSum s := by
  induction s using Multiset.induction_on with
  | empty => simp [edgeLeafSum]
  | cons w s ih =>
    obtain ⟨a,b,c,d⟩ := wingSumFirst s
    simp only [Multiset.map_cons, Multiset.prod_cons, coeffTwo, a,b,c,d,(wing0 _).1,
      (wing0 _).2, (wing1 _).1, (wing1 _).2, one_mul, mul_one]
    have hcons : edgeLeafSum (w ::ₘ s) = (w.clusterOrders.card : YR)*X^w.clusterOrders.card + edgeLeafSum s := by
      simp only [edgeLeafSum, Multiset.map_cons, Multiset.sum_cons]
    rw [hcons, ← ih, ← wing2 w]
    abel

private def allSets (s : Data) : TR := (s.types.map (fun a => 1+tag a.1)).prod

private theorem allSets_formula (s : Data) : allSets s =
    term s.centerPool.card * (s.wings.map allWing).prod * (1+tag s.centerDegree) := by
  have h (w : Multiset WingData) : (((w.bind WingData.clusterOrders).map (fun _ => (1+X : TR))).prod) *
      (w.map (fun a => 1+tag a.clusterOrders.card)).prod = (w.map allWing).prod := by
    induction w using Multiset.induction_on with
    | empty => simp
    | cons a w ih =>
      simp only [Multiset.cons_bind, Multiset.map_add, Multiset.prod_add, Multiset.map_cons,
        Multiset.prod_cons]
      rw [← ih, Multiset.map_const', Multiset.prod_replicate]
      dsimp only [allWing, term]
      ac_rfl
  simp only [allSets, Data.types, Data.hubs, Data.totalPool, Data.wingPool, Multiset.map_add,
    Multiset.map_cons, Multiset.prod_add, Multiset.prod_cons, Multiset.map_map, Function.comp_def]
  have hzero : tag 0 = (X : TR) := by simp only [tag, pow_zero, monomial_one_one_eq_X]
  rw [hzero, ← h s.wings, Multiset.map_const', Multiset.prod_replicate]
  dsimp only [term]
  ac_rfl

private def edgeMoment (s : Data) : YR := edgeLeafSum s.wings +
  X^s.centerDegree * ((s.centerPool.card : YR) + wingPowers s.wings)

private theorem edgeMoment_from_pairs (s : Data) :
    (allSets s - s.independentAt X (1:TR) (C X)).coeff 2 = edgeMoment s := by
  have hI : s.independentAt X (1 : TR) (C X) =
      term s.centerPool.card * (s.wings.map freeWing).prod +
        tag s.centerDegree * term s.wingPool.card := by
    have hp (j : ℕ) : (X : TR) * (C X)^j = tag j := by rw [← map_pow, mul_comm, C_mul_X_eq_monomial, tag]
    simp only [Data.independentAt, poolAtOne, one_pow, mul_one, hp, freeWing]
  have hcard : s.wingPool.card = wingDegreeSum s.wings := by
    simp [Data.wingPool, wingDegreeSum, Multiset.card_bind]
  rw [allSets_formula, hI]
  have decomp (p A F tag P : TR) :
      p*A*(1+tag) - (p*F+tag*P) = p*(A-F)+tag*(p*A-P) := by ring
  rw [decomp, coeff_add, coeffTwo, coeffTwo]
  obtain ⟨a,b,c,d⟩ := wingSumFirst s.wings
  simp only [coeff_sub, coeffTwo, mul_coeff_zero, mul_coeff_one, (term01 _).1, (term01 _).2,
    tag_coeff, a,b,c,d, wingSumSecond, hcard, sub_self, one_mul, zero_mul, mul_one, mul_zero,
    add_zero, zero_add, Nat.reduceEqDiff, if_false, if_true, edgeMoment]
  ring

private def hubPowers (h : Multiset (ℕ×ℕ)) : YR := (h.map (fun a => (X : YR)^a.1)).sum
private def hubWeighted (h : Multiset (ℕ×ℕ)) : YR :=
  (h.map (fun a => (a.1:YR)*(X:YR)^a.1)).sum

private theorem hubPowers_zero (s : Data) : (hubPowers s.hubs).coeff 0 = 0 := by
  have aux (l : Multiset (ℕ×ℕ)) (hp : ∀ a ∈ l, 0 < a.1) : (hubPowers l).coeff 0 = 0 := by
    induction l using Multiset.induction_on with
    | empty => simp [hubPowers]
    | cons a l ih =>
      have he := hp a (Multiset.mem_cons_self a l)
      have hrest := ih (fun b hb => hp b (Multiset.mem_cons_of_mem hb))
      simpa only [hubPowers, Multiset.map_cons, Multiset.sum_cons, coeff_add, coeff_X_pow,
        if_neg he.ne, zero_add] using hrest
  exact aux s.hubs (hubs_pos s)

private theorem edgeResidual (s : Data) :
    edgeMoment s - hubWeighted s.hubs =
    X^s.centerDegree * (hubPowers s.hubs-X^s.centerDegree-C ((s.wings.card:ℚ)-1)) := by
  have hn : s.centerDegree + 1 = s.wings.card + s.centerPool.card := by
    simp only [Data.centerDegree]
    have := s.many
    omega
  have hd : (s.centerDegree : YR)+1=(s.wings.card:YR)+s.centerPool.card := by exact_mod_cast hn
  have hscalar : C ((s.wings.card:ℚ)-1) = (s.wings.card:YR)-1 := by simp
  simp only [edgeMoment, edgeLeafSum, wingPowers, hubWeighted, hubPowers, Data.hubs,
    Multiset.map_cons, Multiset.sum_cons, Multiset.map_map, Function.comp_def, hscalar]
  linear_combination -(X^s.centerDegree) * hd

/-- Equality of the actual three-variable independent-set polynomial identifies
the centre and every wing. Its singleton layer supplies the types. Its pair layer,
subtracted from all pairs, supplies the edge-excess polynomial. No type list,
centre label or wing assignment is an argument of this theorem. -/
theorem independentPolynomial_injective : Function.Injective Data.independentPolynomial := by
  intro s t h
  have ht := types_of_independentPolynomial h
  obtain ⟨hh,hp⟩ := separateTypes ht
  have hAll : allSets s = allSets t := by simp only [allSets, ht]
  have hEdges : edgeMoment s = edgeMoment t := by
    rw [← edgeMoment_from_pairs, ← edgeMoment_from_pairs, hAll, specialize h (X : TR) 1 (C (X : YR))]
  have residue (p : Data) : (edgeMoment p - hubWeighted p.hubs).natTrailingDegree = p.centerDegree := by
    rw [edgeResidual]
    apply centralExcess_from_edges (hubPowers p.hubs) (hubPowers_zero p) _ _ p.many
    dsimp [Data.centerDegree]
    have := p.many
    omega
  have hd := (residue s).symm.trans ((show (edgeMoment s - hubWeighted s.hubs).natTrailingDegree =
      (edgeMoment t - hubWeighted t.hubs).natTrailingDegree by rw [hEdges,hh]).trans (residue t))
  exact recoverProper s t hd hh hp (by
    rw [←specializedProper, ←specializedProper, specialize h (C X) (C (C (RatFunc.X:K))) X])

end DiameterSix.Proper
