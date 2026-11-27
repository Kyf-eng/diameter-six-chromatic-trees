import DiameterSix.ThreeSpin

/-! # The three-color specialization on the original leaves

The following specialization lives in Q[[t]]. The red vertex activity has
zero constant term. The red edge increment is defined directly as minus one,
so no inversion of that activity is needed. -/

noncomputable section
open Classical Finset PowerSeries SimpleGraph DiameterSix.Graph DiameterSix.Centre
namespace DiameterSix.ThreeSpin

def denominator (x y : ℚ) : PS := 1 + X*C ℚ x - C ℚ y
def vertexScale (x y : ℚ) : PS := C ℚ (1-x) * (denominator x y)⁻¹
def originalActivity (x y : ℚ) (k : Colour) : PS :=
  vertexScale x y * activity x y 1 (thirdActivity x y) k
def thirdIncrement (x y : ℚ) : PS :=
  -(X*C ℚ x + C ℚ y + thirdActivity x y) * (thirdActivity x y)⁻¹

private theorem response_scale (y : ℚ) (z d : PS) (h : Colour → PS) (k : Colour) :
    branchResponse (fun i => d*h i) (increments y z) k = d*branchResponse h (increments y z) k := by
  unfold branchResponse
  rw [←mul_sum]
  ring

/-- The exact symbolic leaf transfer for the original uniform activity,
with the stated units supplied by rational parameter inequalities. -/
theorem original_leaf_transfers (x y : ℚ) (hx : x ≠ 1) (hy : y ≠ 0) (hy1 : y ≠ 1) (hxy : x ≠ y) :
    (fun k => branchResponse (originalActivity x y) (increments y (thirdIncrement x y)) k) =
      ![C ℚ x, 1, 0] := by
  have hx' : 1-x ≠ 0 := sub_ne_zero.mpr hx.symm
  have u : denominator x y * (denominator x y)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    simpa [denominator] using sub_ne_zero.mpr hy1.symm)
  have ug : thirdActivity x y * (thirdActivity x y)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    simpa [thirdActivity] using div_ne_zero (sub_ne_zero.mpr hxy) hx')
  have q0 : (1-x)*((x-y)/(1-x)) = x-y := by field_simp
  have q1 : (1-x)*(x^2/(1-x)) = x^2 := by field_simp
  have hg : C ℚ (1-x)*thirdActivity x y = C ℚ (x-y) + X*C ℚ (x^2) := by
    unfold thirdActivity
    rw [mul_add, ←map_mul, q0, mul_left_comm, ←map_mul, q1]
  have spec (f h : PS) (e : C ℚ (1-x) * f = h * denominator x y) : vertexScale x y * f = h := by
    calc
      _ = (C ℚ (1-x) * f) * (denominator x y)⁻¹ := by unfold vertexScale; ring
      _ = _ := by rw [e,mul_assoc,u,mul_one]
  have ci : C ℚ y*C ℚ y⁻¹ = 1 := by rw [←map_mul,mul_inv_cancel₀ hy,map_one]
  funext k
  unfold originalActivity
  rw [response_scale]
  fin_cases k
  · change vertexScale x y * branchResponse (activity x y 1 (thirdActivity x y)) (increments y (thirdIncrement x y)) 0 = C ℚ x
    rw [response_red]
    apply spec
    change C ℚ (1-x) * (C ℚ y + thirdActivity x y) = C ℚ x*denominator x y
    rw [mul_add,hg]
    simp [denominator]
    ring
  · change vertexScale x y * branchResponse (activity x y 1 (thirdActivity x y)) (increments y (thirdIncrement x y)) 1 = 1
    rw [response_blue]
    change vertexScale x y * (X * C ℚ (x^1) + C ℚ y * C ℚ y⁻¹ + thirdActivity x y) = 1
    rw [ci,pow_one]
    apply spec
    rw [mul_add,hg]
    simp [denominator]
    ring
  · change vertexScale x y * branchResponse (activity x y 1 (thirdActivity x y)) (increments y (thirdIncrement x y)) 2 = 0
    rw [response_third]
    change vertexScale x y * (X*C ℚ (x^1) + C ℚ y + thirdActivity x y * (1+thirdIncrement x y)) = 0
    rw [pow_one]
    apply mul_eq_zero_of_right
    unfold thirdIncrement
    linear_combination -(X*C ℚ x + C ℚ y + thirdActivity x y) * ug

section Leaves
variable {V E : Type*} [Fintype V] [Fintype E]

def leafCount (p : E → V) (v : V) : ℕ := (univ.filter (fun l => p l = v)).card
def prunedActivity (x y : ℚ) (p : E → V) (v : V) : Colour → PS :=
  activity x y (leafCount p v + 1) (if leafCount p v = 0 then thirdActivity x y else 0)

private theorem scaled_vertices (G : SimpleGraph V) (A : V → Colour → PS) (b : Colour → PS) (d : PS) :
    vertexSpinEval G (fun v k => d*A v k) b = d^Fintype.card V * vertexSpinEval G A b := by
  unfold vertexSpinEval
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  rw [prod_mul_distrib]
  simp [mul_assoc]

omit [Fintype V] in
private theorem absorb_original (x y : ℚ) (hx : x ≠ 1) (hy : y ≠ 0) (hy1 : y ≠ 1)
    (hxy : x ≠ y) (p : E → V) (v : V) (k : Colour) :
    absorbedActivity p (fun _ => originalActivity x y) (increments y (thirdIncrement x y)) v k =
      vertexScale x y * prunedActivity x y p v k := by
  change originalActivity x y k *
      ∏ _l ∈ univ.filter (fun l => p l = v), branchResponse (originalActivity x y) (increments y (thirdIncrement x y)) k = _
  rw [prod_const]
  change originalActivity x y k * _ ^ leafCount p v = _
  rw [congrFun (original_leaf_transfers x y hx hy hy1 hxy) k]
  fin_cases k
  · simp [originalActivity,prunedActivity,activity,pow_succ,map_pow]
    ring
  · simp [originalActivity,prunedActivity,activity]
  · by_cases h : leafCount p v = 0 <;> simp [prunedActivity,originalActivity,activity,h]

/-- The specialization of the actual uniform spin sum on a tree with a
specified core equals D to the number of core vertices times the actual
spin sum with the local three-color activities. -/
theorem original_spin_pruned (G : SimpleGraph V) (p : E → V) (x y : ℚ)
    (hx : x ≠ 1) (hy : y ≠ 0) (hy1 : y ≠ 1) (hxy : x ≠ y) :
    spinEval (attachLeaves G p) (originalActivity x y) (increments y (thirdIncrement x y)) =
      (vertexScale x y)^Fintype.card V * vertexSpinEval G (prunedActivity x y p) (increments y (thirdIncrement x y)) := by
  change vertexSpinEval (attachLeaves G p) (fun _ => originalActivity x y) _ = _
  rw [vertexSpin_absorbLeaves]
  have h : absorbedActivity p (fun _ => originalActivity x y) (increments y (thirdIncrement x y)) =
      fun v k => vertexScale x y * prunedActivity x y p v k :=
    funext (fun v => funext (absorb_original x y hx hy hy1 hxy p v))
  rw [h,scaled_vertices]

end Leaves

section PresentedTree
variable {I J L E : Type*} [Fintype I] [Fintype J] [Fintype L] [Fintype E]

abbrev CoreVertices (I J L : Type*) := (Unit ⊕ (I ⊕ J)) ⊕ L

/-- The first coordinate is one plus the adjacent original-leaf count.
Only a bare wing root has third color available. -/
def coreRole (c : ℕ) (weights : J → ℕ) (q : L → ℕ) : CoreVertices I J L → ℕ × Bool
  | .inl (.inl _) => (c,false)
  | .inl (.inr (.inl _)) => (1,true)
  | .inl (.inr (.inr j)) => (weights j,false)
  | .inr l => (q l,false)

def realizesRoles (m : E → CoreVertices I J L) (c : ℕ) (weights : J → ℕ) (q : L → ℕ) : Prop :=
  ∀ v, leafCount m v + 1 = (coreRole c weights q v).1 ∧
    (leafCount m v = 0 ↔ (coreRole c weights q v).2 = true)

omit [Fintype I] [Fintype J] [Fintype L] in
private theorem prunedActivity_model (x y : ℚ) (m : E → CoreVertices I J L) (c : ℕ)
    (weights : J → ℕ) (q : L → ℕ) (hm : realizesRoles m c weights q) :
    prunedActivity x y m =
      coreActivity x y c (Sum.elim (fun _ => 1) weights)
        (Sum.elim (fun _ => thirdActivity x y) (fun _ => 0)) q := by
  funext v k
  simp only [prunedActivity, (hm v).1, (hm v).2]
  rcases v with ((u | (i|j)) | l) <;> rfl

def presentedTree (p : L → Unit ⊕ (I ⊕ J)) (m : E → CoreVertices I J L) :
    SimpleGraph (CoreVertices I J L ⊕ E) :=
  attachLeaves (attachLeaves (centralStar (I ⊕ J)) p) m

theorem presentedTree_isTree (p : L → Unit ⊕ (I ⊕ J)) (m : E → CoreVertices I J L) :
    (presentedTree p m).IsTree := by
  apply attachLeaves_isTree
  apply attachLeaves_isTree
  apply attachLeaves_isTree
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨(),?_⟩,isAcyclic_bot⟩
  rintro ⟨⟩
  exact ⟨.nil⟩

/-- The original uniform spin specialization of the actual presented tree.
The parameter hypotheses are fiber counts and the center's core degree. -/
theorem original_spin_eq_observable (x y : ℚ) (hx : x ≠ 1) (hy : y ≠ 0) (hy1 : y ≠ 1) (hxy : x ≠ y)
    (p : L → Unit ⊕ (I ⊕ J)) (m : E → CoreVertices I J L) (c a : ℕ) (weights : J → ℕ) (q : L → ℕ)
    (hm : realizesRoles m c weights q) (hb : ∀ i : I, 0 < (terminalPool p q (.inr (.inl i))).card)
    (ha : a+1 = (terminalPool p q (.inl ())).card + Fintype.card I + Fintype.card J) :
    spinEval (presentedTree p m) (originalActivity x y) (increments y (thirdIncrement x y)) =
      (vertexScale x y)^Fintype.card (CoreVertices I J L) * (C ℚ y *
      centreObservable x y (univ.val.map fun i : I => terminalPool p q (.inr (.inl i)))
        (terminalPool p q (.inl ())) (univ.val.map fun j : J => (weights j,terminalPool p q (.inr (.inr j)))) c a) := by
  rw [presentedTree,original_spin_pruned _ m x y hx hy hy1 hxy,prunedActivity_model x y m c weights q hm]
  rw [actualCore_eq_observable x y hy c a weights _ p q hb ha]

/-- Any actual tree with the same ordinary CSF as this presented input has
the specified spin observation. -/
theorem observation_of_ordinaryCSFEq {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hG : G.IsTree) (x y : ℚ) (hx : x ≠ 1) (hy : y ≠ 0) (hy1 : y ≠ 1) (hxy : x ≠ y)
    (p : L → Unit ⊕ (I ⊕ J)) (m : E → CoreVertices I J L)
    (he : OrdinaryCSFEq G (presentedTree p m)) (c a : ℕ) (weights : J → ℕ) (q : L → ℕ)
    (hm : realizesRoles m c weights q) (hb : ∀ i : I, 0 < (terminalPool p q (.inr (.inl i))).card)
    (ha : a+1 = (terminalPool p q (.inl ())).card + Fintype.card I + Fintype.card J) :
    spinEval G (originalActivity x y) (increments y (thirdIncrement x y)) =
      (vertexScale x y)^Fintype.card (CoreVertices I J L) * (C ℚ y *
      centreObservable x y (univ.val.map fun i : I => terminalPool p q (.inr (.inl i)))
        (terminalPool p q (.inl ())) (univ.val.map fun j : J => (weights j,terminalPool p q (.inr (.inr j)))) c a) :=
  (spinEval_eq_of_ordinaryCSFEq hG (presentedTree_isTree p m) he _ _).trans
    (original_spin_eq_observable x y hx hy hy1 hxy p m c a weights q hm hb ha)

private theorem cancel_normalization (x y : ℚ) (hx : x ≠ 1) (hy : y ≠ 0) (hy1 : y ≠ 1)
    (N : ℕ) {u v : PS} (h : vertexScale x y ^ N * (C ℚ y*u) = vertexScale x y ^ N * (C ℚ y*v)) : u = v := by
  have du : denominator x y * (denominator x y)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    simpa [denominator] using sub_ne_zero.mpr hy1.symm)
  have di : (denominator x y)⁻¹ ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at du
    exact zero_ne_one du
  have d : vertexScale x y ≠ 0 :=
    mul_ne_zero (by simpa only [map_zero] using
      (PowerSeries.C_injective (R := ℚ)).ne (sub_ne_zero.mpr hx.symm)) di
  exact mul_left_cancel₀ (by simpa using hy : C ℚ y ≠ 0) (mul_left_cancel₀ (pow_ne_zero _ d) h)

/-- Data of a finite, presented tree with a leafy center. All compatibility
conditions concern its actual leaf and terminal parent maps. -/
structure LeafyModel (I J L E : Type*) [Fintype I] [Fintype J] [Fintype L] [Fintype E] where
  parent : L → Unit ⊕ (I ⊕ J)
  leafParent : E → CoreVertices I J L
  centerWeight : ℕ
  centerExcess : ℕ
  weights : J → ℕ
  orders : L → ℕ
  roles : realizesRoles leafParent centerWeight weights orders
  nonemptyBare : ∀ i : I, 0 < (terminalPool parent orders (.inr (.inl i))).card
  degree : centerExcess + 1 = (terminalPool parent orders (.inl ())).card + Fintype.card I + Fintype.card J

namespace LeafyModel
variable (M : LeafyModel I J L E)

def graph := presentedTree M.parent M.leafParent
def bare := univ.val.map fun i : I => terminalPool M.parent M.orders (.inr (.inl i))
def centralPool := terminalPool M.parent M.orders (.inl ())
def leafy := univ.val.map fun j : J => (M.weights j,terminalPool M.parent M.orders (.inr (.inr j)))

def observable (x y : ℚ) : PS :=
  centreObservable x y M.bare M.centralPool M.leafy M.centerWeight M.centerExcess

private theorem card_pools (w : Multiset Wing) :
    (pools w).card = (w.map fun i => i.2.card).sum := by
  induction w using Multiset.induction_on with
  | empty => simp [pools]
  | cons i w ih => simpa [pools] using congrArg (i.2.card + ·) ih

/-- Every terminal occurrence belongs to one and only one of the central,
bare-wing or leafy-wing terminal pools. -/
theorem terminal_count :
    M.centralPool.card + (M.bare.map Multiset.card).sum + (pools M.leafy).card = Fintype.card L := by
  classical
  calc
    _ = ∑ v : Unit ⊕ (I ⊕ J), (terminalPool M.parent M.orders v).card := by
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique]
      simp only [centralPool,bare,leafy,card_pools,Finset.sum,Multiset.map_map,Function.comp_apply,add_assoc]
    _ = _ := by
      have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := M.parent) (fun _ _ => mem_univ _)
      calc
        _ = ∑ v, (univ.filter (fun l => M.parent l = v)).card := by
          apply sum_congr rfl
          intro v _
          unfold terminalPool
          rw [Multiset.card_map, ←Finset.card_def]
          apply congrArg Finset.card
          ext l
          simp
        _ = _ := by simpa only [card_univ] using h.symm

theorem spin_eq (x y : ℚ) (hx : x ≠ 1) (hy : y ≠ 0) (hy1 : y ≠ 1) (hxy : x ≠ y) :
    spinEval M.graph (originalActivity x y) (increments y (thirdIncrement x y)) =
      vertexScale x y ^ Fintype.card (CoreVertices I J L) * (C ℚ y * M.observable x y) :=
  original_spin_eq_observable x y hx hy hy1 hxy M.parent M.leafParent M.centerWeight M.centerExcess
    M.weights M.orders M.roles M.nonemptyBare M.degree

variable {I' J' L' E' : Type*} [Fintype I'] [Fintype J'] [Fintype L'] [Fintype E']
variable (N : LeafyModel I' J' L' E')

/-- Equal ordinary CSFs give equal three-color center observations for
actual presented trees of common core order. -/
theorem observable_of_ordinaryCSFEq (x y : ℚ) (hx : x ≠ 1) (hy : y ≠ 0) (hy1 : y ≠ 1) (hxy : x ≠ y)
    (he : OrdinaryCSFEq M.graph N.graph)
    (hc : Fintype.card (CoreVertices I J L) = Fintype.card (CoreVertices I' J' L')) :
    M.observable x y = N.observable x y := by
  have h := spinEval_eq_of_ordinaryCSFEq (presentedTree_isTree M.parent M.leafParent)
    (presentedTree_isTree N.parent N.leafParent) he (originalActivity x y) (increments y (thirdIncrement x y))
  change spinEval M.graph _ _ = spinEval N.graph _ _ at h
  rw [M.spin_eq x y hx hy hy1 hxy, N.spin_eq x y hx hy hy1 hxy, ←hc] at h
  exact cancel_normalization x y hx hy hy1 _ h

/-- The leafy-center recovery theorem with its three-color input supplied
by the ordinary CSFs of the two actual trees. The other inputs are the
known bare wing pools, residual terminal pool and interior type multiset. -/
theorem recover_center_of_ordinaryCSFEq {n y d : ℕ} (hy : 1 < y) (hd : 0 < d) (heven : 2 ∣ y)
    (hn : n+1 ≤ y) (he : OrdinaryCSFEq M.graph N.graph)
    (hbags : M.bare = N.bare) (hmax : ∃ s ∈ M.bare, s.card = d)
    (hbare : ∀ s ∈ M.bare, 0 < s.card ∧ s.card ≤ d)
    (hs : M.centralPool.card ≤ n) (hr : N.centralPool.card ≤ n)
    (hsq : ∀ i ∈ M.centralPool, i ≤ n) (hrq : ∀ i ∈ N.centralPool, i ≤ n)
    (total : M.centralPool + pools M.leafy = N.centralPool + pools N.leafy)
    (types : (M.centerWeight,M.centerExcess) ::ₘ rootTypes M.leafy =
      (N.centerWeight,N.centerExcess) ::ₘ rootTypes N.leafy) :
    M.centerWeight = N.centerWeight ∧ M.centerExcess = N.centerExcess ∧ M.centralPool = N.centralPool := by
  have hyq : (1:ℚ) < y := by exact_mod_cast hy
  have hxq := rootX_gt hyq hd
  have hc : Fintype.card (CoreVertices I J L) = Fintype.card (CoreVertices I' J' L') := by
    have hi := congrArg Multiset.card hbags
    have hj := congrArg Multiset.card types
    simp [bare] at hi
    simp [rootTypes,leafy] at hj
    have hp := congrArg Multiset.card total
    simp only [Multiset.card_add] at hp
    have hb := congrArg (fun t : Multiset (Multiset ℕ) => (t.map Multiset.card).sum) hbags
    have hm := M.terminal_count
    have hn' := N.terminal_count
    dsimp only at hb
    simp only [CoreVertices,Fintype.card_sum]
    omega
  have obs := M.observable_of_ordinaryCSFEq N (rootX y d) y (ne_of_gt (hyq.trans hxq))
    (ne_of_gt (lt_trans zero_lt_one hyq)) (ne_of_gt hyq) (ne_of_gt hxq) he hc
  unfold observable at obs
  rw [←hbags] at obs
  exact recover_from_wing_products hy hd heven hn M.bare hmax hbare _ _ _ _ hs hr hsq hrq total types obs

end LeafyModel

end PresentedTree
end DiameterSix.ThreeSpin
