import DiameterSix.StarSpin
import DiameterSix.CoreTypesGraph

/-! Two-colour edge weights before specializing at a slope. Evaluate on
original vertices, eliminate their leaves, and condition on the centre
of the remaining star of stars. -/

namespace DiameterSix.TwoColour
open Classical Finset SimpleGraph Graph
open scoped BigOperators
noncomputable section
variable {F U L W D : Type*} [Field F] [Fintype U] [Fintype L] [Fintype W] [Fintype D]

def activity (x t : F) : Bool → F := fun k => if k then -(1-t) else x

def increment (x z t : F) : Bool → F := fun k =>
  if k then (x-1+t*(1-z))/(1-t) else (1-x)/x

private theorem leaf_response (x z t : F) (hx : x ≠ 0) (ht : 1-t ≠ 0) (k : Bool) :
    (∑ j, activity x t j) + activity x t k * increment x z t k =
      t * (if k then z else 1) := by
  cases k <;> simp [Fintype.sum_bool, activity, increment] <;> field_simp
  all_goals ring

def prunedActivity (x z t : F) (l : ℕ) (k : Bool) :=
  activity x t k * (if k then z else 1)^l

theorem spin_eq_pruned (T : SimpleGraph U) (p : L → U) (x z t : F)
    (hx : x ≠ 0) (ht : 1-t ≠ 0) :
    spinEval (attachLeaves T p) (activity x t) (increment x z t) =
      t^Fintype.card L * vertexSpinEval T
        (fun u => prunedActivity x z t (CoreTypesGraph.leafCount p u)) (increment x z t) := by
  rw [spin_attachLeaves, vertexSpinEval, mul_sum]
  apply sum_congr rfl
  intro c _
  simp only [leaf_response x z t hx ht, prod_mul_distrib, prod_const, card_univ,
    prunedActivity]
  have regroup := (prod_fiberwise_of_maps_to' (s := univ) (t := univ) (g := p)
    (fun _ _ => mem_univ _) (fun v => (if c v then z else 1))).symm
  simp only [CoreTypesGraph.leafCount,prod_const] at regroup ⊢
  rw [regroup]
  ac_rfl

/-- At α=1 this is the ordinary terminal product. At α=z/x it is the
terminal product conditional on selecting the adjacent hub. -/
def terminal (p : D → Unit ⊕ W) (h : D → ℕ) (v : Unit ⊕ W) (z t α : F) : F :=
  ∏ d ∈ @Finset.filter D (fun d => p d = v) (Classical.decPred _) univ, (1 - (1-t*α)*z^(h d))

def countAt (p : D → Unit ⊕ W) (v : Unit ⊕ W) : ℕ :=
  (@Finset.filter D (fun d => p d = v) (Classical.decPred _) univ).card

private theorem cluster_response (x z t : F) (hx : x ≠ 0) (ht : 1-t ≠ 0) (h : ℕ) :
    branchResponse (prunedActivity x z t h) (increment x z t) false =
        1-(1-t)*z^h ∧
    branchResponse (prunedActivity x z t h) (increment x z t) true =
        x*(1-(1-t*(z/x))*z^h) := by
  constructor <;> simp [branchResponse,Fintype.sum_bool,prunedActivity,activity,increment] <;>
    field_simp <;> ring

omit [Fintype W] in
private theorem hub_activity (p : D → Unit ⊕ W) (l : (Unit ⊕ W) ⊕ D → ℕ)
    (v : Unit ⊕ W) (x z t : F) (hx : x ≠ 0) (ht : 1-t ≠ 0) :
    let H := absorbedActivity p (fun v => prunedActivity x z t (l v)) (increment x z t) v
    H false = x * terminal p (fun d => l (.inr d)) v z t 1 ∧
    H true = -(1-t) * x^(countAt p v) * z^(l (.inl v)) *
      terminal p (fun d => l (.inr d)) v z t (z/x) := by
  dsimp only
  have h0 (d : D) := (cluster_response x z t hx ht (l (.inr d))).1
  have h1 (d : D) := (cluster_response x z t hx ht (l (.inr d))).2
  constructor
  · simp [absorbedActivity,prunedActivity,activity,h0,terminal]
  · simp only [absorbedActivity,h1,prod_mul_distrib,prod_const,terminal,countAt]
    simp [prunedActivity,activity]
    ring

/-- The two centre colours give two explicit products. All leaf counts and
terminal occurrences are allowed, and all apparent terminal denominators
have already been cleared. -/
def measurement (p : D → Unit ⊕ W) (l : (Unit ⊕ W) ⊕ D → ℕ) (x z t : F) : F :=
  let P := fun v => terminal p (fun d => l (.inr d)) v z t 1
  let Q := fun v => terminal p (fun d => l (.inr d)) v z t (z/x)
  let V := fun v => x^(countAt p v) * z^(l (.inl v))
  x * P (.inl ()) * (∏ w, (P (.inr w) - (1-t) * V (.inr w) * Q (.inr w))) -
    (1-t) * V (.inl ()) * Q (.inl ()) * x^(Fintype.card W) *
      ∏ w, (P (.inr w) - (1-t*(z/x)) * V (.inr w) * Q (.inr w))

theorem core_eq_measurement (p : D → Unit ⊕ W) (l : (Unit ⊕ W) ⊕ D → ℕ) (x z t : F)
    (hx : x ≠ 0) (ht : 1-t ≠ 0) :
    vertexSpinEval (attachLeaves (centralStar W) p) (fun u => prunedActivity x z t (l u))
      (increment x z t) = measurement p l x z t := by
  let H := absorbedActivity p (fun u => prunedActivity x z t (l u)) (increment x z t)
  let P := fun v => terminal p (fun d => l (.inr d)) v z t 1
  let Q := fun v => terminal p (fun d => l (.inr d)) v z t (z/x)
  let V := fun v => x^(countAt p v) * z^(l (.inl v))
  have blue (v) : H v false = x * P v := (hub_activity p l v x z t hx ht).1
  have red (v) : H v true = -(1-t) * V v * Q v := by
    rw [show H v true = _ from (hub_activity p l v x z t hx ht).2]
    dsimp only [V,Q]
    ring
  have wb (v) : branchResponse (H v) (increment x z t) false =
      P v - (1-t)*V v*Q v := by
    simp only [branchResponse,Fintype.sum_bool,blue,red,increment, Bool.false_eq_true, if_false]
    field_simp
    ring
  have wr (v) : branchResponse (H v) (increment x z t) true =
      x * (P v - (1-t*(z/x))*V v*Q v) := by
    simp only [branchResponse,Fintype.sum_bool,blue,red,increment, if_true]
    field_simp
    ring
  rw [vertexSpin_twoLevel]
  change (∑ k, H (.inl ()) k * ∏ w, branchResponse (H (.inr w)) (increment x z t) k) = _
  simp only [Fintype.sum_bool,wb,wr,blue,red,prod_mul_distrib,prod_const,card_univ]
  change _ = x * P (.inl ()) * _ - (1-t) * V (.inl ()) * Q (.inl ()) * x^(Fintype.card W) * _
  ring

theorem original_eq_measurement (p : D → Unit ⊕ W) (m : L → (Unit ⊕ W) ⊕ D) (x z t : F)
    (hx : x ≠ 0) (ht : 1-t ≠ 0) :
    spinEval (attachLeaves (attachLeaves (centralStar W) p) m) (activity x t) (increment x z t) =
      t^Fintype.card L * measurement p (CoreTypesGraph.leafCount m) x z t := by
  rw [spin_eq_pruned _ _ _ _ _ hx ht,core_eq_measurement _ _ _ _ _ hx ht]

end
end DiameterSix.TwoColour
