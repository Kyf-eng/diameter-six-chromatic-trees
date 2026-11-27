import DiameterSix.Reconstruction.SignaturePairEdges
import DiameterSix.Reconstruction.GeometryOneBare

/-! Third-colour terms for the two adjacent bare vertices. A red vertex
outside the pair incurs one inverse-y factor per adjacency to that pair. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph PowerSeries ThreeSpin Centre
noncomputable section
variable {V : Type*} [Fintype V]

theorem inner_adjacent (G : SimpleGraph V) {a b : V} (ab : G.Adj a b) :
    innerEdges G {a,b} = 1 := by
  rw [inner_insert G {b} a (by simpa using ab.ne),innerEdges_singleton]
  rw [card_as_sum,sum_singleton,if_pos ab]

private theorem blue_taken (G : SimpleGraph V) (Q : Finset V) (hp : ∀ v, 0 < G.degree v)
    {y : ℚ} (hy : y ≠ 0) :
    y^(Qᶜ.card)*(y⁻¹)^(innerEdges G Qᶜ) =
      blueBackground G y * y^(∑ v ∈ Q, (G.degree v-1)) * (y⁻¹)^(innerEdges G Q) := by
  have deg : (∑ v ∈ Q, G.degree v) = (∑ v ∈ Q, (G.degree v-1)) + Q.card := by
    calc
      _ = ∑ v ∈ Q, ((G.degree v-1) + 1) := sum_congr rfl (fun v _ => (Nat.sub_add_cancel (hp v)).symm)
      _ = _ := by simp [sum_add_distrib]
  have h := inner_complement_degree G Q
  rw [deg] at h
  have hc := card_compl_add_card Q
  calc
    _ = y^(Fintype.card V + ∑ v ∈ Q, (G.degree v-1)) *
        (y⁻¹)^(G.edgeFinset.card + innerEdges G Q) := balance (by omega) hy
    _ = _ := by simp only [blueBackground,pow_add];ring

private def adjacentPenalty (G : SimpleGraph V) (v u : V) (y : ℚ) :=
  if G.Adj v u then y⁻¹ else 1

private theorem blue_triple (G : SimpleGraph V) {a b u : V} (ab : G.Adj a b) (ua : u ≠ a) (ub : u ≠ b)
    (hp : ∀ v, 0 < G.degree v) {y : ℚ} (hy : y ≠ 0) :
    y^(({u,a,b} : Finset V)ᶜ.card)*(y⁻¹)^(innerEdges G ({u,a,b} : Finset V)ᶜ) =
      blueBackground G y * y^(G.degree u-1) * y^(G.degree a-1) * y^(G.degree b-1) *
      y⁻¹ * adjacentPenalty G a u y * adjacentPenalty G b u y := by
  rw [blue_taken G _ hp hy,inner_insert G {a,b} u (by simp [ua,ub]),inner_adjacent G ab]
  have neq := ab.ne
  have symma := G.adj_comm u a
  have symmb := G.adj_comm u b
  rw [card_as_sum,sum_insert (by simpa using ab.ne : a ∉ ({b} : Finset V)),sum_singleton]
  by_cases ha : G.Adj a u <;> by_cases hb : G.Adj b u <;>
    simp [sum_insert,ua,ub,neq,symma,symmb,ha,hb,adjacentPenalty,pow_add,hy] <;> ring

private theorem gammaEdge (x y : ℚ) (hx : x ≠ 1) (hxy : x ≠ y) :
    (thirdActivity x y)^2 * (1+thirdIncrement x y) =
      -(PowerSeries.X*PowerSeries.C ℚ x + PowerSeries.C ℚ y)*thirdActivity x y := by
  have h0 : constantCoeff ℚ (thirdActivity x y) ≠ 0 := by
    simpa [thirdActivity] using div_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hx.symm)
  have hu := PowerSeries.mul_inv_cancel (thirdActivity x y) h0
  unfold thirdIncrement
  linear_combination
    -(PowerSeries.X*PowerSeries.C ℚ x + PowerSeries.C ℚ y+thirdActivity x y)*thirdActivity x y*hu

private def noRedPair (a d : ℕ) (x y : ℚ) :=
  coeff ℚ 1 ((thirdActivity x y)^2*(1+thirdIncrement x y)) * y^(a+d)*y⁻¹

private theorem pair_subset_bare {n : V → ℕ} {a b : V} (ha : n a = 0) (hb : n b = 0) :
    {a,b} ⊆ bareVertices n := by
  intro z hz
  obtain rfl | hb' := mem_insert.mp hz
  · simp [bareVertices,ha]
  · have := mem_singleton.mp hb'
    subst z
    simp [bareVertices,hb]

private theorem noRed_pair (G : SimpleGraph V) (n : V → ℕ) (x y : ℚ) {a b : V}
    (ab : G.Adj a b) (ha : n a = 0) (hb : n b = 0) (hp : ∀ v, 0 < G.degree v) (hy : y ≠ 0) :
    coeff ℚ 1 (paintedTerm G n x y ∅ {a,b}) =
      blueBackground G y * noRedPair (G.degree a-1) (G.degree b-1) x y := by
  rw [paintedTerm_blocks _ _ _ _ _ _ (by simp) (pair_subset_bare ha hb)]
  simp only [card_empty,pow_zero,prod_empty,map_one,one_mul,empty_union,
    innerEdges_empty,inner_adjacent G ab,pow_one,card_pair ab.ne]
  let f := thirdActivity x y
  let z := thirdIncrement x y
  let A := y^(({a,b} : Finset V)ᶜ.card)
  let B := (y⁻¹)^(innerEdges G ({a,b} : Finset V)ᶜ)
  have e : f^2*C ℚ A*((1+z)*C ℚ B) = (f^2*(1+z))*C ℚ (A*B) := by rw [map_mul];ring
  rw [←map_pow]
  change coeff ℚ 1 (f^2*C ℚ A*((1+z)*C ℚ B)) = _
  rw [e,coeff_mul_C]
  have hAB := blue_pair G a b ab.ne (hp a) (hp b) hy
  change A*B = _ at hAB
  rw [hAB,if_pos ab.symm]
  simp only [noRedPair,pow_add,f,z]
  ring

private theorem red_pair (G : SimpleGraph V) (n : V → ℕ) (x y : ℚ) {a b u : V}
    (ab : G.Adj a b) (ua : u ≠ a) (ub : u ≠ b) (ha : n a = 0) (hb : n b = 0)
    (hp : ∀ v, 0 < G.degree v) (hx : x ≠ 1) (hy : y ≠ 0) (hxy : x ≠ y) :
    coeff ℚ 1 (paintedTerm G n x y {u} {a,b}) =
      -(blueBackground G y * jointWeight G n x y u * ((x-y)/(1-x)) *
        y^((G.degree a-1)+(G.degree b-1))) * adjacentPenalty G a u y * adjacentPenalty G b u y := by
  rw [paintedTerm_blocks _ _ _ _ _ _ (by simp [Ne.symm ua,Ne.symm ub]) (pair_subset_bare ha hb)]
  have un : ({u} : Finset V) ∪ {a,b} = {u,a,b} := by ext v;simp;tauto
  simp only [card_singleton,pow_one,prod_singleton,un,innerEdges_singleton,pow_zero,one_mul,
    inner_adjacent G ab,card_pair ab.ne]
  rw [←map_pow]
  let f := thirdActivity x y
  let z := thirdIncrement x y
  let w := x^(n u+1)
  let A := y^(({u,a,b} : Finset V)ᶜ.card)
  let B := (y⁻¹)^(innerEdges G ({u,a,b} : Finset V)ᶜ)
  have e : X*C ℚ w*f^2*C ℚ A*((1+z)*C ℚ B) = X*((f^2*(1+z))*C ℚ (w*(A*B))) := by
    simp only [map_mul]; ring
  change coeff ℚ (0+1) (X*C ℚ w*f^2*C ℚ A*((1+z)*C ℚ B)) = _
  rw [e,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
  have g : f^2*(1+z) = _ := gammaEdge x y hx hxy
  rw [g]
  simp only [map_mul,map_neg,map_add,constantCoeff_X,constantCoeff_C,zero_mul,zero_add,
    thirdActivity,map_div, map_sub,add_zero]
  have hAB : A*B = _ := blue_triple G ab ua ub hp hy
  rw [hAB]
  unfold w jointWeight
  rw [pow_add]
  generalize (x-y)/(1-x) = scalar
  field_simp [hy]
  ring

abbrev OutsidePair (a b : V) := {u : V // u ∈ ({a,b} : Finset V)ᶜ}

def pairNeighbours (G : SimpleGraph V) (a b v : V) : Finset (OutsidePair a b) :=
  univ.filter (fun i => G.Adj v i.val)

def pairBaseline (a d : ℕ) (x y : ℚ) :=
  (x+x^2/(1-x))*(y^a+y^d) + noRedPair a d x y +
    2*x*((x-y)/(1-x))*y^(a+d)*y⁻¹

theorem pairBaseline_comm (a d : ℕ) (x y : ℚ) : pairBaseline a d x y = pairBaseline d a x y := by
  simp only [pairBaseline,noRedPair,Nat.add_comm a d,add_comm (y^a) (y^d)]

theorem outside_ne (a b : V) (u : OutsidePair a b) : u.val ≠ a ∧ u.val ≠ b := by
  simpa only [mem_compl,mem_insert,mem_singleton,not_or] using u.property

omit [Fintype V] in
private theorem sum_four (a b : V) (hn : a ≠ b) (f : Finset V → ℚ) :
    ∑ j ∈ ({a,b} : Finset V).powerset, f j = f ∅ + f {a} + f {b} + f {a,b} := by
  have subsets : ({a,b} : Finset V).powerset = {∅,{a},{b},{a,b}} := by
    ext S
    rw [mem_powerset]
    constructor
    · intro h
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · have e : S = {a,b} := Finset.Subset.antisymm h (by intro v hv;rcases mem_insert.mp hv with rfl|hv;exact ha;exact (mem_singleton.mp hv) ▸ hb)
        simp [e]
      · have e : S = {a} := by
          ext v
          constructor
          · intro hv
            obtain rfl | h' := mem_insert.mp (h hv)
            · simp
            · exact (hb ((mem_singleton.mp h') ▸ hv)).elim
          · intro hv; exact (mem_singleton.mp hv) ▸ ha
        simp [e]
      · have e : S = {b} := by
          ext v
          constructor
          · intro hv
            exact (mem_insert.mp (h hv)).resolve_left (fun e => ha (e ▸ hv))
          · intro hv; exact (mem_singleton.mp hv) ▸ hb
        simp [e]
      · have e : S = ∅ := by
          apply eq_empty_iff_forall_not_mem.mpr
          intro v hv
          exact (mem_insert.mp (h hv)).elim (fun e => ha (e ▸ hv)) (fun e => hb ((mem_singleton.mp e) ▸ hv))
        simp [e]
    · intro h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp
  have ea : ({a} : Finset V) ≠ {a,b} := by intro e;have : b ∈ ({a} : Finset V) := e ▸ (by simp);exact hn (mem_singleton.mp this).symm
  have eb : ({b} : Finset V) ≠ {a,b} := by intro e;have : a ∈ ({b} : Finset V) := e ▸ (by simp);exact hn (mem_singleton.mp this)
  rw [subsets]
  rw [sum_insert (by simp [(singleton_ne_empty a).symm,(singleton_ne_empty b).symm,(insert_ne_empty a {b}).symm]),sum_insert (by simp [hn,ea]),
    sum_insert (by simpa using eb),sum_singleton]
  ring

theorem sum_split_pair {R : Type*} [AddCommMonoid R] (a b : V) (hab : a ≠ b) (f : V → R) :
    ∑ v, f v = f a + f b + ∑ u : OutsidePair a b, f u.val := by
  let Q : Finset V := {a,b}
  rw [←sum_add_sum_compl Q]
  congr 1
  · simp [Q,hab]
  · exact sum_subtype Qᶜ (fun _ => Iff.rfl) f

/-- The measured first coefficient consists of a symmetric term from the two
bare vertices and the four possible third-colour subsets for every other
red vertex. Junctions of the same weight still contribute separately. -/
theorem adjacent_pair_firstMarks (G : SimpleGraph V) {E : Type*} [Fintype E] (p : E → V)
    {a b : V} (ab : G.Adj a b) (bare : bareVertices (ThreeSpin.leafCount p) = {a,b})
    (hp : ∀ u, 0 < G.degree u) (x y : ℚ) (hx : x ≠ 1) (hy : y ≠ 0) (hxy : x ≠ y) :
    firstMarks G p x y = blueBackground G y *
      (pairBaseline (G.degree a-1) (G.degree b-1) x y +
        BareNeighbours.pairRed (pairNeighbours G a b a) (pairNeighbours G a b b)
        (fun u => jointWeight G (ThreeSpin.leafCount p) x y u.val) (G.degree a-1) (G.degree b-1)
          y ((x-y)/(1-x))) := by
  let n := ThreeSpin.leafCount p
  let A := G.degree a-1
  let D := G.degree b-1
  let B := blueBackground G y
  let g := (x-y)/(1-x)
  let w := jointWeight G n x y
  let K := fun (r j : Finset V) => coeff ℚ 1 (paintedTerm G n x y r j)
  let T := fun (u : V) (j : Finset V) => if u ∉ j then K {u} j else 0
  let S := ({a,b} : Finset V).powerset
  have ha : n a = 0 := (mem_filter.mp (show a ∈ bareVertices n by rw [bare];simp)).2
  have hb : n b = 0 := (mem_filter.mp (show b ∈ bareVertices n by rw [bare];simp)).2
  have red (u : V) : K {u} ∅ = B*w u := by
    rw [show K {u} ∅ = _ from sample_one_red G n x y u,mul_assoc,blue_one G u (hp u) hy]
    dsimp only [w,B,jointWeight];ring
  have third (v : V) (hv : n v = 0) :
      K ∅ {v} = B*(x^2/(1-x))*y^(G.degree v-1) := by
    rw [show K ∅ {v} = _ from sample_one_third G n x y v hv,mul_assoc,blue_one G v (hp v) hy]
    ring
  have rt (u v : V) (hne : u ≠ v) (hv : n v = 0) :
      K {u} {v} = B*w u*g*y^(G.degree v-1)*adjacentPenalty G v u y := by
    rw [show K {u} {v} = _ from sample_red_third G n x y u v hne hv,
      mul_assoc (x^_ * _),blue_pair G u v hne (hp u) (hp v) hy]
    dsimp only [B,w,g,jointWeight,adjacentPenalty];ring
  have nr : (∑ j ∈ S, K ∅ j) = B*((x^2/(1-x))*(y^A + y^D) + noRedPair A D x y) := by
    rw [sum_four a b ab.ne,show K ∅ ∅ = 0 from sample_empty ..,third a ha,third b hb,
      show K ∅ {a,b} = _ from noRed_pair G n x y ab ha hb hp hy]
    dsimp only [B,A,D];ring
  have wa : w a = x * y^A := by simp [w,jointWeight,A,ha]
  have wb : w b = x * y^D := by simp [w,jointWeight,D,hb]
  have ra : (∑ j ∈ S, T a j) = B*(x*y^A + x*g*y^(A+D)*y⁻¹) := by
    rw [sum_four a b ab.ne]
    simp only [T,not_mem_empty,if_true,mem_singleton,not_true_eq_false,if_false,ab.ne,
      not_false_eq_true,mem_insert,true_or,red,rt a b ab.ne hb,wa,adjacentPenalty,ab.symm,pow_add]
    dsimp only [A,D];ring
  have rb : (∑ j ∈ S, T b j) = B*(x*y^D + x*g*y^(A+D)*y⁻¹) := by
    rw [sum_four a b ab.ne]
    simp only [T,not_mem_empty,if_true,mem_singleton,not_true_eq_false,if_false,ab.ne.symm,
      not_false_eq_true,mem_insert,or_true,red,rt b a ab.ne.symm ha,wb,adjacentPenalty,ab,pow_add]
    dsimp only [A,D];ring
  have rest (u : OutsidePair a b) : ∑ j ∈ S,T u.val j =
      B*(w u.val*(1+g*y^A*adjacentPenalty G a u.val y + g*y^D*adjacentPenalty G b u.val y -
        g*y^(A+D)*adjacentPenalty G a u.val y*adjacentPenalty G b u.val y)) := by
    obtain ⟨ua,ub⟩ := outside_ne a b u
    rw [sum_four a b ab.ne]
    simp only [T,not_mem_empty,if_true,mem_singleton,ua,ub,mem_insert,false_or,
      not_false_eq_true,red,rt u.val a ua ha,rt u.val b ub hb,
      show K {u.val} {a,b} = _ from red_pair G n x y ab ua ub ha hb hp hx hy hxy]
    dsimp only [B,w,g,A,D];ring
  have start : firstMarks G p x y = (∑ j ∈ S, K ∅ j) + ∑ u, ∑ j ∈ S, T u j := by
    unfold firstMarks
    rw [bare,sum_add_distrib,sum_comm]
  rw [start,nr,sum_split_pair a b ab.ne,ra,rb]
  simp_rw [rest]
  rw [←mul_sum]
  change _ = B*(pairBaseline A D x y +
    ∑ i : OutsidePair a b, w i.val*(1+g*y^A*(if i ∈ pairNeighbours G a b a then y⁻¹ else 1) +
      g*y^D*(if i ∈ pairNeighbours G a b b then y⁻¹ else 1) -
      g*y^(A+D)*(if i ∈ pairNeighbours G a b a then y⁻¹ else 1)*
        (if i ∈ pairNeighbours G a b b then y⁻¹ else 1)))
  simp only [pairNeighbours,mem_filter,mem_univ,true_and,adjacentPenalty,pairBaseline,g]
  ring

end
end DiameterSix.Geometry
