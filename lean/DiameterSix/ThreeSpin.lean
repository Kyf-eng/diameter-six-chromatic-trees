import DiameterSix.StarSpin
import DiameterSix.Centre
import Mathlib.Data.Matrix.Notation

/-! # The three-color transfer at a terminal and at a wing root

Colors 0, 1 and 2 are red, blue and the third color respectively.  The
common factor D per core vertex is omitted from vertex activities.  In
the leafy-center case two third-colored vertices cannot be adjacent, so
their interaction may be arbitrary. -/

noncomputable section
open Classical Finset PowerSeries DiameterSix.Graph DiameterSix.Centre
namespace DiameterSix.ThreeSpin

abbrev Colour := Fin 3

/-- Monochromatic edge increments, with a free third-color increment. -/
def increments (y : ℚ) (z : PS) : Colour → PS := ![-1, C ℚ y⁻¹ - 1, z]

/-- The activity after stripping original leaves and removing D.
The last coordinate vanishes at every original-leaf parent. -/
def activity (x y : ℚ) (w : ℕ) (third : PS) : Colour → PS :=
  ![X * C ℚ (x^w), C ℚ y, third]

theorem response_red (y : ℚ) (z : PS) (h : Colour → PS) :
    branchResponse h (increments y z) 0 = h 1 + h 2 := by
  simp [branchResponse,increments,Fin.sum_univ_three]
  ring

theorem response_blue (y : ℚ) (z : PS) (h : Colour → PS) :
    branchResponse h (increments y z) 1 = h 0 + h 1 * C ℚ y⁻¹ + h 2 := by
  simp [branchResponse,increments,Fin.sum_univ_three]
  ring

theorem response_third (y : ℚ) (z : PS) (h : Colour → PS) :
    branchResponse h (increments y z) 2 = h 0 + h 1 + h 2 * (1+z) := by
  simp [branchResponse,increments,Fin.sum_univ_three]
  ring

/-- A terminal of order q sends the three parent colors the factors
Y, 1+t x^q and Y(1+t x^q/Y). -/
theorem terminal_transfers (x y : ℚ) (hy : y ≠ 0) (q : ℕ) (z : PS) :
    (fun k => branchResponse (activity x y q 0) (increments y z) k) =
      ![C ℚ y, 1 + X*C ℚ (x^q), C ℚ y * (1+X*C ℚ (x^q/y))] := by
  have hi : C ℚ y * C ℚ y⁻¹ = 1 := by rw [←map_mul,mul_inv_cancel₀ hy,map_one]
  have hd : C ℚ y * C ℚ (x^q/y) = C ℚ (x^q) := by
    rw [←map_mul]
    congr 1
    field_simp
  funext k
  fin_cases k
  · simp [response_red,activity]
  · simp [response_blue,activity,hi,add_comm]
  · simp [response_third,activity]
    simp only [map_pow] at hd
    linear_combination -X * hd

/-- Multiply the responses of all terminal occurrences, then apply the
root's own activity. Equal terminal sizes give repeated factors. -/
def rootActivity (x y : ℚ) (w : ℕ) (third z : PS) (s : Multiset ℕ) (k : Colour) : PS :=
  activity x y w third k *
    (s.map (fun q => branchResponse (activity x y q 0) (increments y z) k)).prod

private theorem constant_product (u : PS) (s : Multiset ℕ) :
    (s.map (fun _ => u)).prod = u^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih => simp [ih,pow_succ']

private theorem split_product (u : PS) (f : ℕ → PS) (s : Multiset ℕ) :
    (s.map (fun q => u*f q)).prod = u^s.card * (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih => simp [ih,pow_succ']; ring

theorem root_activity_colors (x y : ℚ) (hy : y ≠ 0) (w : ℕ) (g z : PS) (s : Multiset ℕ) :
    rootActivity x y w g z s =
      ![X*C ℚ (x^w*y^s.card), C ℚ y * terminalProduct x s,
        g*C ℚ (y^s.card)*shiftedTerminal x y s] := by
  funext k
  unfold rootActivity
  simp_rw [congrFun (terminal_transfers x y hy _ z) k]
  fin_cases k
  · simp [activity,constant_product,map_mul,map_pow,mul_assoc]
  · rfl
  · simp [activity,split_product,shiftedTerminal,map_pow,mul_assoc]

/-- The blue parent of a bare wing receives the paper's B factor. -/
theorem bare_blue (x y : ℚ) (hy : y ≠ 0) (z : PS) (s : Multiset ℕ) :
    branchResponse (rootActivity x y 1 (thirdActivity x y) z s) (increments y z) 1 =
      blueFactor x y s := by
  rw [response_blue,root_activity_colors x y hy]
  have hi : C ℚ y * C ℚ y⁻¹ = 1 := by rw [←map_mul,mul_inv_cancel₀ hy,map_one]
  simp [blueFactor]
  linear_combination terminalProduct x s * hi

/-- The red parent receives Y times the paper's C factor whenever
the bare wing has a terminal. -/
theorem bare_red (x y : ℚ) (hy : y ≠ 0) (z : PS) (s : Multiset ℕ) (hs : 0 < s.card) :
    branchResponse (rootActivity x y 1 (thirdActivity x y) z s) (increments y z) 0 =
      C ℚ y * redFactor x y s := by
  rw [response_red,root_activity_colors x y hy]
  have hp : y*y^(s.card-1) = y^s.card := by
    rw [←pow_succ']
    congr 1
    omega
  have hc := congrArg (C ℚ) hp
  simp only [map_mul,map_pow] at hc
  simp [redFactor]
  linear_combination -(thirdActivity x y * shiftedTerminal x y s) * hc

theorem leafy_blue (x y : ℚ) (hy : y ≠ 0) (w : ℕ) (z : PS) (s : Multiset ℕ) :
    branchResponse (rootActivity x y w 0 z s) (increments y z) 1 =
      terminalProduct x s + X*C ℚ (x^w*y^s.card) := by
  rw [response_blue,root_activity_colors x y hy]
  have hi : C ℚ y * C ℚ y⁻¹ = 1 := by rw [←map_mul,mul_inv_cancel₀ hy,map_one]
  simp
  linear_combination terminalProduct x s * hi

theorem leafy_red (x y : ℚ) (hy : y ≠ 0) (w : ℕ) (z : PS) (s : Multiset ℕ) :
    branchResponse (rootActivity x y w 0 z s) (increments y z) 0 = C ℚ y * terminalProduct x s := by
  rw [response_red,root_activity_colors x y hy]
  simp

/-- Sum over the center color after independently conditioning all wing
roots. Here the center is leafy, so its third coordinate vanishes. -/
def centerSum (x y : ℚ) (z : PS) (bare : Multiset (Multiset ℕ)) (s : Multiset ℕ)
    (w : Multiset Wing) (c : ℕ) : PS :=
  ∑ k : Colour, rootActivity x y c 0 z s k *
    ((bare.map fun h => branchResponse (rootActivity x y 1 (thirdActivity x y) z h) (increments y z) k).prod *
      (w.map fun i => branchResponse (rootActivity x y i.1 0 z i.2) (increments y z) k).prod)

private theorem terminal_add (x : ℚ) (s t : Multiset ℕ) :
    terminalProduct x (s+t) = terminalProduct x s * terminalProduct x t := by
  simp [terminalProduct]

private theorem terminal_pools (x : ℚ) (w : Multiset Wing) :
    terminalProduct x (pools w) = (w.map fun i => terminalProduct x i.2).prod := by
  induction w using Multiset.induction_on with
  | empty => simp [pools,terminalProduct]
  | cons i w ih => simpa [pools,terminal_add] using congrArg (terminalProduct x i.2 * ·) ih

/-- The written observation with the central terminal denominator cancelled. -/
theorem centreObservable_products (x y : ℚ) (bare : Multiset (Multiset ℕ)) (s : Multiset ℕ)
    (w : Multiset Wing) (c a : ℕ) :
    centreObservable x y bare s w c a =
      (bare.map (blueFactor x y)).prod * (terminalProduct x s * leafyProduct x y w) +
      X*C ℚ (x^c*y^a) * ((w.map fun i => terminalProduct x i.2).prod * (bare.map (redFactor x y)).prod) := by
  have unit : terminalProduct x s * (terminalProduct x s)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    simpa [coeff_zero_eq_constantCoeff_apply] using (terminalProduct_zero x s).trans_ne one_ne_zero)
  unfold centreObservable
  rw [terminal_add,terminal_pools]
  linear_combination
    X*C ℚ (x^c*y^a)*(w.map fun i => terminalProduct x i.2).prod*(bare.map (redFactor x y)).prod * unit

/-- The transfer product and the formal-power-series observation used by
center recovery agree including the all-blue normalization factor Y. -/
theorem centerSum_eq_observable (x y : ℚ) (hy : y ≠ 0) (z : PS) (bare : Multiset (Multiset ℕ))
    (s : Multiset ℕ) (w : Multiset Wing) (c a : ℕ) (hb : ∀ h ∈ bare, 0 < h.card)
    (ha : a + 1 = s.card + bare.card + w.card) :
    centerSum x y z bare s w c = C ℚ y * centreObservable x y bare s w c a := by
  have br :
      bare.map (fun h => branchResponse (rootActivity x y 1 (thirdActivity x y) z h) (increments y z) 0) =
        bare.map (fun h => C ℚ y * redFactor x y h) :=
    Multiset.map_congr rfl fun h hh => bare_red x y hy z h (hb h hh)
  have power : (C ℚ y)^s.card * (C ℚ y)^bare.card * (C ℚ y)^w.card =
      C ℚ y * (C ℚ y)^a := by rw [←pow_add,←pow_add,←ha,pow_succ']
  have split {T : Type} (v : Multiset T) (f : T → PS) :
      (v.map (fun i => C ℚ y * f i)).prod = (C ℚ y)^v.card * (v.map f).prod := by
    simp [Multiset.prod_map_mul]
  rw [centerSum, Fin.sum_univ_three, br, split, centreObservable_products]
  simp_rw [bare_blue x y hy,leafy_blue x y hy,leafy_red x y hy]
  rw [split]
  unfold leafyProduct
  simp only [root_activity_colors x y hy,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,zero_mul,zero_add,add_zero,map_mul,map_pow]
  change _ = C ℚ y *
    ((bare.map (blueFactor x y)).prod * (terminalProduct x s *
        (w.map fun i => terminalProduct x i.2 + X * ((C ℚ x)^i.1 * (C ℚ y)^i.2.card)).prod) +
      X * ((C ℚ x)^c * (C ℚ y)^a) *
        ((w.map fun i => terminalProduct x i.2).prod * (bare.map (redFactor x y)).prod))
  linear_combination X*(C ℚ x)^c*(w.map fun i => terminalProduct x i.2).prod *
    (bare.map (redFactor x y)).prod * power

section Core
variable {W L : Type*} [Fintype W] [Fintype L]

/-- The terminal orders incident with one specified vertex of the center star. -/
def terminalPool (p : L → Unit ⊕ W) (q : L → ℕ) (v : Unit ⊕ W) : Multiset ℕ :=
  (univ.filter (fun l => p l = v)).val.map q

def coreActivity (x y : ℚ) (c : ℕ) (weights : W → ℕ) (third : W → PS) (q : L → ℕ) :
    (Unit ⊕ W) ⊕ L → Colour → PS
  | .inl (.inl _) => activity x y c 0
  | .inl (.inr j) => activity x y (weights j) (third j)
  | .inr l => activity x y (q l) 0

omit [Fintype W] in
private theorem absorbed_eq (x y : ℚ) (c : ℕ) (weights : W → ℕ) (third : W → PS)
    (z : PS) (p : L → Unit ⊕ W) (q : L → ℕ) (v : Unit ⊕ W) :
    absorbedActivity p (coreActivity x y c weights third q) (increments y z) v =
      rootActivity x y (v.elim (fun _ => c) weights) (v.elim (fun _ => 0) third) z (terminalPool p q v) := by
  funext k
  cases v <;> simp [absorbedActivity,rootActivity,terminalPool,coreActivity,Multiset.map_map,Function.comp_def,Finset.prod] <;>
    left <;> congr!

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The finite occurrence indices distinguish repeated bare wings and repeated
leafy wings. Both kinds of terminal pools are read from the actual parent map. -/
theorem actualCore_eq_centerSum (x y : ℚ) (c : ℕ) (weights : J → ℕ) (z : PS)
    (p : L → Unit ⊕ (I ⊕ J)) (q : L → ℕ) :
    vertexSpinEval (attachLeaves (centralStar (I ⊕ J)) p)
      (coreActivity x y c (Sum.elim (fun _ => 1) weights)
        (Sum.elim (fun _ => thirdActivity x y) (fun _ => 0)) q) (increments y z) =
    centerSum x y z (univ.val.map fun i : I => terminalPool p q (.inr (.inl i)))
      (terminalPool p q (.inl ()))
      (univ.val.map fun j : J => (weights j,terminalPool p q (.inr (.inr j)))) c := by
  rw [vertexSpin_twoLevel]
  simp_rw [absorbed_eq]
  unfold centerSum
  apply sum_congr rfl
  intro k _
  rw [Fintype.prod_sum_type]
  simp only [Finset.prod, Multiset.map_map, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

/-- A genuine two-level core evaluated at the local three-color activities
gives exactly the series passed to the leafy-center recovery lemma. -/
theorem actualCore_eq_observable (x y : ℚ) (hy : y ≠ 0) (c a : ℕ) (weights : J → ℕ) (z : PS)
    (p : L → Unit ⊕ (I ⊕ J)) (q : L → ℕ)
    (hb : ∀ i : I, 0 < (terminalPool p q (.inr (.inl i))).card)
    (ha : a + 1 = (terminalPool p q (.inl ())).card + Fintype.card I + Fintype.card J) :
    vertexSpinEval (attachLeaves (centralStar (I ⊕ J)) p)
      (coreActivity x y c (Sum.elim (fun _ => 1) weights)
        (Sum.elim (fun _ => thirdActivity x y) (fun _ => 0)) q) (increments y z) =
    C ℚ y * centreObservable x y (univ.val.map fun i : I => terminalPool p q (.inr (.inl i)))
      (terminalPool p q (.inl ()))
      (univ.val.map fun j : J => (weights j,terminalPool p q (.inr (.inr j)))) c a := by
  rw [actualCore_eq_centerSum]
  apply centerSum_eq_observable x y hy
  · intro h hh
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hh
    exact hb i
  · simpa using ha

end Core

end DiameterSix.ThreeSpin
