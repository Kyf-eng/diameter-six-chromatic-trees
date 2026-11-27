import DiameterSix.Reconstruction.GeometryMarks

/-! On the genuine first-order three-colour layer, isolate the neighbours
of the unique bare vertex. Vertex weights and core degrees are kept jointly. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph Graph ThreeSpin Centre PowerSeries
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V]

@[simp] theorem innerEdges_empty (G : SimpleGraph V) : innerEdges G ∅ = 0 := by
  unfold innerEdges
  apply Finset.card_eq_zero.mpr
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_filter,Finset.not_mem_empty,iff_false]
    rintro ⟨_,h⟩
    exact h u (Sym2.mem_mk_left _ _)

@[simp] theorem innerEdges_singleton (G : SimpleGraph V) (u : V) : innerEdges G {u} = 0 := by
  unfold innerEdges
  apply Finset.card_eq_zero.mpr
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_filter,mem_edgeFinset,Sym2.mem_iff,mem_singleton,Finset.not_mem_empty,iff_false]
    rintro ⟨ha,h⟩
    exact ha.ne ((h a (.inl rfl)).trans (h b (.inr rfl)).symm)

private theorem incidence_sub (G : SimpleGraph V) (u : V) : G.incidenceFinset u ⊆ G.edgeFinset := by
  rw [incidenceFinset_eq_filter]
  exact filter_subset _ _

theorem innerEdges_compl_one (G : SimpleGraph V) (u : V) :
    innerEdges G ({u} : Finset V)ᶜ + G.degree u = G.edgeFinset.card := by
  have he : G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ ({u} : Finset V)ᶜ) =
      G.edgeFinset \ G.incidenceFinset u := by
    ext e
    rw [incidenceFinset_eq_filter]
    simp only [mem_filter,mem_compl,mem_singleton,mem_sdiff]
    constructor
    · rintro ⟨he,h⟩
      exact ⟨he, fun hx => h u hx.2 rfl⟩
    · rintro ⟨he,h⟩
      exact ⟨he,fun _ hw eq => h ⟨he,eq ▸ hw⟩⟩
  rw [innerEdges,he,←card_incidenceFinset_eq_degree,card_sdiff_add_card_eq_card (incidence_sub G u)]

theorem innerEdges_compl_pair (G : SimpleGraph V) (u v : V) (hne : u ≠ v) :
    innerEdges G ({u,v} : Finset V)ᶜ + G.degree u + G.degree v =
      G.edgeFinset.card + if G.Adj u v then 1 else 0 := by
  let eu := G.incidenceFinset u
  let ev := G.incidenceFinset v
  have he : G.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ ({u,v} : Finset V)ᶜ) = G.edgeFinset \ (eu∪ev) := by
    ext e
    simp only [eu,ev,incidenceFinset_eq_filter,mem_filter,mem_compl,mem_insert,mem_singleton,mem_sdiff,mem_union]
    constructor
    · rintro ⟨ha,h⟩
      exact ⟨ha,fun h' => h'.elim (fun hu => h u hu.2 (.inl rfl)) (fun hv => h v hv.2 (.inr rfl))⟩
    · rintro ⟨ha,h⟩
      exact ⟨ha,fun w hw e => e.elim (fun hwu => h (.inl ⟨ha,hwu ▸ hw⟩)) (fun hwv => h (.inr ⟨ha,hwv ▸ hw⟩))⟩
  have hmeet : eu∩ev = if G.Adj u v then {s(u,v)} else ∅ := by
    ext e
    have pair := @Sym2.mem_and_mem_iff V u v e hne
    simp only [eu,ev,incidenceFinset_eq_filter,mem_inter,mem_filter]
    by_cases ha : G.Adj u v
    · simp [ha, ←pair, and_left_comm, and_assoc, and_comm]
      rintro hu hv
      exact (pair.mp ⟨hu,hv⟩).symm ▸ ha
    · simp only [ha,if_false,Finset.not_mem_empty,iff_false]
      rintro ⟨⟨hg,hu⟩,_,hv⟩
      exact ha (mem_edgeFinset.mp (pair.mp ⟨hu,hv⟩ ▸ hg))
  have hcount := card_union_add_card_inter eu ev
  have hrest : (G.edgeFinset \ (eu∪ev)).card + (eu∪ev).card = G.edgeFinset.card :=
    card_sdiff_add_card_eq_card (Finset.union_subset (incidence_sub G u) (incidence_sub G v))
  rw [hmeet] at hcount
  rw [innerEdges,he]
  rw [show eu.card = G.degree u from G.card_incidenceFinset_eq_degree u,
    show ev.card = G.degree v from G.card_incidenceFinset_eq_degree v] at hcount
  by_cases ha : G.Adj u v <;> simp only [ha,if_true,if_false,card_singleton,card_empty] at hcount ⊢ <;> omega

theorem sample_empty (G : SimpleGraph V) (n : V → ℕ) (x y : ℚ) :
    coeff ℚ 1 (paintedTerm G n x y ∅ ∅) = 0 := by
  rw [paintedTerm_blocks _ _ _ _ _ _ (by simp) (by simp)]
  simp [←map_mul,←map_pow]

/-- Each red mark at u in the all-blue background contributes its weight
and the blue edges not incident to u. -/
theorem sample_one_red (G : SimpleGraph V) (n : V → ℕ) (x y : ℚ) (u : V) :
    coeff ℚ 1 (paintedTerm G n x y {u} ∅) =
      x^(n u+1)*y^(({u} : Finset V)ᶜ.card)*(y⁻¹)^(innerEdges G ({u} : Finset V)ᶜ) := by
  rw [paintedTerm_blocks _ _ _ _ _ _ (by simp) (by simp)]
  simp only [card_singleton,pow_one,prod_singleton,card_empty,pow_zero,mul_one,union_empty,
    innerEdges_singleton,innerEdges_empty,one_mul]
  rw [mul_assoc,mul_assoc, ← (map_pow (C ℚ)), ←map_mul, ←map_mul]
  simp [coeff_succ_X_mul,mul_assoc]

theorem sample_one_third (G : SimpleGraph V) (n : V → ℕ) (x y : ℚ) (b : V) (hb : n b = 0) :
    coeff ℚ 1 (paintedTerm G n x y ∅ {b}) =
      (x^2/(1-x))*y^(({b} : Finset V)ᶜ.card)*(y⁻¹)^(innerEdges G ({b} : Finset V)ᶜ) := by
  rw [paintedTerm_blocks _ _ _ _ _ _ (by simp) (by simpa [bareVertices] using hb)]
  simp only [card_empty,pow_zero,prod_empty,map_one,one_mul,card_singleton,pow_one,empty_union,
    innerEdges_singleton,innerEdges_empty]
  simp [thirdActivity,←map_pow,coeff_mul_C,coeff_succ_X_mul]

theorem sample_red_third (G : SimpleGraph V) (n : V → ℕ) (x y : ℚ) (u b : V)
    (hne : u ≠ b) (hb : n b = 0) :
    coeff ℚ 1 (paintedTerm G n x y {u} {b}) =
      x^(n u+1)*((x-y)/(1-x))*y^(({u,b} : Finset V)ᶜ.card)*(y⁻¹)^(innerEdges G ({u,b} : Finset V)ᶜ) := by
  rw [paintedTerm_blocks _ _ _ _ _ _ (by simpa using hne.symm) (by simpa [bareVertices] using hb)]
  have hu : ({u} : Finset V) ∪ {b} = {u,b} := by ext; simp
  simp only [card_singleton,pow_one,prod_singleton,hu,innerEdges_singleton,pow_zero,one_mul]
  simp [mul_assoc,← map_pow,coeff_succ_X_mul,thirdActivity,coeff_zero_eq_constantCoeff_apply]

theorem balance {i j k l : ℕ} (h : i+l=k+j) {y : ℚ} (hy : y ≠ 0) :
    y^i*(y⁻¹)^j = y^k*(y⁻¹)^l := by
  rw [inv_pow,inv_pow,←div_eq_mul_inv,←div_eq_mul_inv,
    div_eq_div_iff (pow_ne_zero _ hy) (pow_ne_zero _ hy),←pow_add,←pow_add,h]

def blueBackground (G : SimpleGraph V) (y : ℚ) :=
  y^(Fintype.card V) * (y⁻¹)^G.edgeFinset.card

theorem blue_one (G : SimpleGraph V) (u : V) (hu : 0 < G.degree u) {y : ℚ} (hy : y ≠ 0) :
    y^(({u} : Finset V)ᶜ.card) * (y⁻¹)^(innerEdges G ({u} : Finset V)ᶜ) =
      blueBackground G y * y^(G.degree u-1) := by
  have hc := card_compl_add_card ({u} : Finset V)
  rw [card_singleton] at hc
  have he := innerEdges_compl_one G u
  unfold blueBackground
  rw [mul_right_comm _ _ (y^_),←pow_add]
  exact balance (by omega) hy

theorem blue_pair (G : SimpleGraph V) (u b : V) (hub : u ≠ b)
    (hu : 0 < G.degree u) (hb : 0 < G.degree b) {y : ℚ} (hy : y ≠ 0) :
    y^(({u,b} : Finset V)ᶜ.card) * (y⁻¹)^(innerEdges G ({u,b} : Finset V)ᶜ) =
      blueBackground G y * y^(G.degree u-1) * y^(G.degree b-1) *
        (if G.Adj b u then y⁻¹ else 1) := by
  have hc := card_compl_add_card ({u,b} : Finset V)
  rw [card_insert_of_not_mem (fun h => hub (mem_singleton.mp h)),card_singleton] at hc
  have he := innerEdges_compl_pair G u b hub
  unfold blueBackground
  calc
    _ = y^(Fintype.card V + (G.degree u-1) + (G.degree b-1)) *
          (y⁻¹)^(G.edgeFinset.card + if G.Adj u b then 1 else 0) := by
      apply balance _ hy
      split_ifs at he ⊢ <;> omega
    _ = _ := by
      rw [G.adj_comm u b]
      by_cases ha : G.Adj b u <;> simp [ha,pow_add] <;> ring

private theorem split_bare_sum {R : Type*} [AddCommMonoid R] (b : V) (f : V → R) :
    ∑ u, f u = f b + ∑ u : {u : V // u ≠ b}, f u := by
  rw [←add_sum_erase _ _ (mem_univ b)]
  congr 1
  exact sum_subtype _ (fun u => by simp) f

def jointWeight (G : SimpleGraph V) (n : V → ℕ) (x y : ℚ) (u : V) :=
  x^(n u+1)*y^(G.degree u-1)

def bareNeighbours (G : SimpleGraph V) (b : V) : Finset {u // u ≠ b} :=
  univ.filter fun u => G.Adj b u.val

/-- The actual one-red part of the unrooted three-colour first coefficient,
including the term where the sole bare vertex supplies its own red or third colour. -/
theorem sole_bare_firstMarks (G : SimpleGraph V) {E : Type*} [Fintype E] (p : E → V)
    (b : V) (sole : bareVertices (ThreeSpin.leafCount p) = {b})
    (hp : ∀ u, 0 < G.degree u) (x y : ℚ) (hy : y ≠ 0) :
    firstMarks G p x y = blueBackground G y *
      ((x+x^2/(1-x))*y^(G.degree b-1) +
      BareNeighbours.oneRed (bareNeighbours G b) (fun u => jointWeight G (ThreeSpin.leafCount p) x y u.val)
        (G.degree b-1) y ((x-y)/(1-x))) := by
  let n := ThreeSpin.leafCount p
  let w := jointWeight G n x y
  let B := blueBackground G y
  let g := (x-y)/(1-x)
  have hb : n b = 0 := (mem_filter.mp (show b ∈ bareVertices n by rw [sole]; simp)).2
  have red (u : V) : coeff ℚ 1 (paintedTerm G n x y {u} ∅) = B*w u := by
    rw [sample_one_red,mul_assoc,blue_one G u (hp u) hy]
    dsimp only [B,w,jointWeight]
    ring
  have bare : coeff ℚ 1 (paintedTerm G n x y ∅ {b}) = B*(x^2/(1-x))*y^(G.degree b-1) := by
    rw [sample_one_third G n x y b hb,mul_assoc,blue_one G b (hp b) hy]
    dsimp only [B]
    ring
  have pair (u : V) (hu : u ≠ b) : coeff ℚ 1 (paintedTerm G n x y {u} {b}) =
      B * w u * g * y^(G.degree b-1) * (if G.Adj b u then y⁻¹ else 1) := by
    rw [sample_red_third G n x y u b hu hb,mul_assoc (x^_ * _),blue_pair G u b hu (hp u) (hp b) hy]
    dsimp only [B,w,g,jointWeight]
    ring
  have sets : ({b} : Finset V).powerset = {∅,{b}} := by ext j; simp [Finset.subset_singleton_iff']
  have block : firstMarks G p x y =
      B*w b + (∑ u : {u // u ≠ b}, B*w u.val) + (B*(x^2/(1-x))*y^(G.degree b-1) +
      ∑ u : {u // u ≠ b}, B*w u.val*g*y^(G.degree b-1)*(if G.Adj b u.val then y⁻¹ else 1)) := by
    have hn : (∅ : Finset V) ∉ ({{b}} : Finset (Finset V)) :=
      fun h => (Finset.singleton_ne_empty b) (Finset.mem_singleton.mp h).symm
    rw [firstMarks,sole,sets,sum_insert hn,sum_singleton]
    simp only [mem_singleton,not_mem_empty,not_false_eq_true,if_true,sample_empty,zero_add]
    change (∑ u, coeff ℚ 1 (paintedTerm G n x y {u} ∅)) +
      (coeff ℚ 1 (paintedTerm G n x y ∅ {b}) +
      ∑ u, if u ≠ b then coeff ℚ 1 (paintedTerm G n x y {u} {b}) else 0) = _
    simp_rw [red,bare]
    rw [split_bare_sum b (fun u => B*w u)]
    congr 2
    rw [split_bare_sum b]
    simp only [ne_eq,not_true_eq_false,ite_false,zero_add]
    apply sum_congr rfl
    intro u _
    simp [u.property,pair]
  have wb : w b = x*y^(G.degree b-1) := by simp [w,jointWeight,hb]
  rw [block,wb]
  change _ = B*((x+x^2/(1-x))*y^(G.degree b-1) +
    ∑ u : {u // u ≠ b}, w u.val * (1+g*y^(G.degree b-1)*
      (if u ∈ bareNeighbours G b then y⁻¹ else 1)))
  simp only [bareNeighbours,mem_filter,mem_univ,true_and,mul_add,mul_one,sum_add_distrib,
    mul_sum]
  ring_nf
  simp only [mul_left_comm,mul_comm,mul_assoc]

end
end DiameterSix.Geometry
