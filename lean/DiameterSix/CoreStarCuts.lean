import DiameterSix.SpinLeaves
import DiameterSix.StarTransform
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The ordinary cut table in the star coordinates of the pruned forest

A retained edge subset is a genuine spanning forest of the core. Its two
block statistics are the number of core vertices and the number of original
leaves whose parent lies in that component.
-/

namespace DiameterSix.CoreStarCuts
open Classical Finset SimpleGraph DiameterSix.Graph
open scoped BigOperators
noncomputable section

variable {U L K R : Type*} [Fintype U] [Fintype L] [Fintype K] [CommRing R]

private def vertices (H : SimpleGraph U) (C : H.ConnectedComponent) :=
  (univ.filter fun v => H.connectedComponentMk v = C).card

private def leaves (H : SimpleGraph U) (p : L → U) (C : H.ConnectedComponent) :=
  (univ.filter fun l => H.connectedComponentMk (p l) = C).card

/-- A product over the actual connected components of a spanning core forest. -/
def blocks (H : SimpleGraph U) (p : L → U) (localFactor : ℕ → ℕ → R) : R :=
  ∏ C ∈ univ.image H.connectedComponentMk, localFactor (vertices H C) (leaves H p C)

private theorem component_sum (H : SimpleGraph U) (hc : H.IsAcyclic) (p : L → U)
    (a b u : K → R) :
    (∑ c : U → K, if ∀ v w, H.Adj v w → c v = c w then
      ((∏ v, a (c v)) * ∏ e ∈ H.edgeFinset, b (c e.out.1)) * ∏ l, u (c (p l)) else 0) =
    blocks H p (fun k l => ∑ i, a i^k * b i^(k-1) * u i^l) := by
  let f := H.connectedComponentMk
  let es := fun C => (H.edgeFinset.filter (fun e => f e.out.1 = C)).card
  have hn (C : H.ConnectedComponent) : vertices H C - 1 = es C := by
    have h := component_edge_card_add_one H hc C
    change es C + 1 = vertices H C at h
    omega
  have hsur : Function.Surjective f := Quot.mk_surjective
  letI : Fintype H.ConnectedComponent := Fintype.ofSurjective f hsur
  have him : univ.image f = univ := image_univ_of_surjective hsur
  symm
  calc
    _ = ∏ C : H.ConnectedComponent, ∑ i, a i^(vertices H C) * b i^(es C) * u i^(leaves H p C) := by
      unfold blocks
      change (∏ C ∈ univ.image f, _) = _
      simp only [him, hn]
    _ = ∑ g : H.ConnectedComponent → K, ∏ C, a (g C)^(vertices H C) *
      b (g C)^(es C) * u (g C)^(leaves H p C) := Fintype.prod_sum _
    _ = ∑ g : H.ConnectedComponent → K, ((∏ v, a (g (f v))) *
      ∏ e ∈ H.edgeFinset, b (g (f e.out.1))) * ∏ l, u (g (f (p l))) := by
      apply sum_congr rfl
      intro g _
      simp only [prod_mul_distrib]
      have hv := prod_fiberwise_of_maps_to' (s := univ) (t := univ) (g := f)
        (fun _ _ => mem_univ _) (fun C => a (g C))
      have he := prod_fiberwise_of_maps_to' (s := H.edgeFinset) (t := univ) (g := fun e => f e.out.1)
        (fun _ _ => mem_univ _) (fun C => b (g C))
      have hl := prod_fiberwise_of_maps_to' (s := univ) (t := univ) (g := fun l => f (p l))
        (fun _ _ => mem_univ _) (fun C => u (g C))
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (by simpa [vertices, f] using hv)
        (by simpa [es] using he)) (by simpa [leaves, f] using hl)
    _ = _ := sum_component_colorings H (fun c => ((∏ v, a (c v)) *
      ∏ e ∈ H.edgeFinset, b (c e.out.1)) * ∏ l, u (c (p l)))

/-- Sum a local component weight over all retained edge subsets of the core. -/
def coreSum (T : SimpleGraph U) (p : L → U) (localFactor : ℕ → ℕ → R) : R :=
  ∑ F ∈ T.edgeFinset.powerset, blocks (fromEdgeSet (F : Set (Sym2 U))) p localFactor

/-- Expand the spin sum on the actual leaf-extended graph into core forests.
The core may have arbitrary vertices carrying zero original leaves. -/
theorem spin_eq_coreSum (T : SimpleGraph U) (ht : T.IsAcyclic) (p : L → U) (a b : K → R) :
    spinEval (attachLeaves T p) a b =
    coreSum T p (fun k l => ∑ i, a i^k * b i^(k-1) * ((∑ j, a j) + a i * b i)^l) := by
  let E := T.edgeFinset
  let H := fun F : Finset (Sym2 U) => fromEdgeSet (F : Set (Sym2 U))
  let mono := fun (c : U → K) (e : Sym2 U) => (e.map c).IsDiag
  let inter := fun (c : U → K) (e : Sym2 U) => if mono c e then b (c e.out.1) else 0
  let u := fun i => (∑ j, a j) + a i * b i
  let inner := fun (c : U → K) (F : Finset (Sym2 U)) =>
    ((∏ v, a (c v)) * ∏ e ∈ F, inter c e) * ∏ l, u (c (p l))
  have piece (F : Finset (Sym2 U)) (hF : F ⊆ E) :
      (∑ c, inner c F) = blocks (H F) p (fun k l => ∑ i, a i^k*b i^(k-1)*u i^l) := by
    have hedges (inst : Fintype (H F).edgeSet) : @SimpleGraph.edgeFinset U (H F) inst = F := by
      ext e
      simp only [H, mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_diff, Finset.mem_coe,
        Set.mem_setOf_eq, and_iff_left_iff_imp]
      exact fun he => not_isDiag_of_mem_edgeFinset (hF he)
    have hle : H F ≤ T := by
      change fromEdgeSet (F : Set (Sym2 U)) ≤ T
      rw [← delete_complement_eq_retained F hF]
      exact T.deleteEdges_le _
    have hac : (H F).IsAcyclic := fun _ w hw => ht (w.mapLe hle) (hw.mapLe hle)
    rw [← component_sum (H F) hac p a b u, hedges]
    apply sum_congr rfl
    intro c _
    have hm : (∀ e ∈ F, mono c e) ↔ ∀ x y, (H F).Adj x y → c x = c y := by
      conv_lhs => rw [← hedges (inferInstance : Fintype (H F).edgeSet)]
      simp [Sym2.forall, mono]
    by_cases hgood : ∀ e ∈ F, mono c e
    · rw [if_pos (hm.mp hgood)]
      unfold inner
      congr 2
      exact prod_congr rfl fun e he => if_pos (hgood e he)
    · rw [if_neg (fun hh => hgood (hm.mpr hh))]
      push_neg at hgood
      obtain ⟨e, he, hbad⟩ := hgood
      simp [inner, prod_eq_zero he (show inter c e = 0 from if_neg hbad)]
  rw [spin_attachLeaves]
  calc
    _ = ∑ c : U → K, ∑ F ∈ E.powerset, inner c F := by
      apply sum_congr rfl
      intro c _
      change ((∏ v, a (c v)) * ∏ e ∈ E, (1 + inter c e)) * ∏ l, u (c (p l)) = _
      rw [prod_one_add, mul_sum, sum_mul]
    _ = _ := by
      rw [sum_comm, coreSum]
      exact sum_congr rfl (fun F hF => piece F (mem_powerset.mp hF))

/-- A core component with k vertices and l incident original leaves, after
the binomial change to independent star coordinates. -/
def starBlock (z : ℕ → R) (k l : ℕ) : R :=
  ∑ j ∈ range k, ((k-1).choose j : R) * (-(z 1))^j * z (k+l-j)

private theorem coreSum_congr (T : SimpleGraph U) (p : L → U) (f g : ℕ → ℕ → R)
    (he : ∀ k l, 0 < k → k ≤ Fintype.card U → l ≤ Fintype.card L → f k l = g k l) :
    coreSum T p f = coreSum T p g := by
  unfold coreSum
  apply sum_congr rfl
  intro F _
  unfold blocks
  apply prod_congr rfl
  intro C hc
  obtain ⟨v,_,hv⟩ := mem_image.mp hc
  exact he _ _ (card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩) (card_le_univ _) (card_le_univ _)

variable {E : Type*} [Field E] [CharZero E]

/-- Distinct integer nodes realize arbitrary prescribed finite star moments.
The activities may vanish. -/
private theorem moment_exists (N : ℕ) (z : ℕ → E) :
    ∃ a : Fin (N+1) → E, ∀ m ≤ N, ∑ i, a i*(i.val : E)^m = z (m+1) := by
  let y := fun i : Fin (N+1) => (i.val : E)
  let moment := fun (a : Fin (N+1) → E) (m : Fin (N+1)) => ∑ i, a i * y i^m.val
  have hy : Function.Injective y := fun _ _ he => Fin.ext (Nat.cast_injective he)
  have hu := (Matrix.vandermonde y).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hy))
  have hsur : Function.Surjective moment := Matrix.vecMul_surjective_iff_isUnit.mpr hu
  obtain ⟨a,ha⟩ := hsur (fun m => z (m.val+1))
  exact ⟨a, fun m hm => congrFun ha ⟨m, by omega⟩⟩

omit [CharZero E] in
private theorem shiftedMoment (a y : K → E) (z : E) (hz : ∑ i, a i = z) (k l : ℕ) :
    (∑ i, a i^(k+1) * ((y i-z)/a i)^k * ((∑ j, a j)+a i*((y i-z)/a i))^l) =
    ∑ j ∈ range (k+1), (k.choose j : E)*(-z)^j * ∑ i, a i*y i^(k-j+l) := by
  have hi (i : K) : a i^(k+1) * ((y i-z)/a i)^k * (z+a i*((y i-z)/a i))^l =
      a i*((-z)+y i)^k * (y i)^l := by
    by_cases ha : a i = 0
    · simp [ha]
    · have hcancel : a i*((y i-z)/a i) = y i-z := by field_simp
      rw [show a i^(k+1) * ((y i-z)/a i)^k = a i*(a i*((y i-z)/a i))^k by
        rw [mul_pow, pow_succ]; ring, hcancel]
      ring
  simp only [hz,hi]
  calc
    _ = ∑ i, ∑ j ∈ range (k+1), (k.choose j : E)*(-z)^j * (a i*y i^(k-j+l)) := by
      apply sum_congr rfl
      intro i _
      rw [add_pow, mul_sum, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    _ = _ := by rw [sum_comm]; simp only [mul_sum]

omit [CharZero E] in
private theorem starMoment {N : ℕ} (z : ℕ → E) (a : Fin (N+1) → E)
    (hm : ∀ m ≤ N, ∑ i, a i*(i.val : E)^m = z (m+1)) (k l : ℕ) (hp : 0 < k)
    (hb : k+l ≤ N+1) :
    (∑ i, a i^k * (((i.val : E)-z 1)/a i)^(k-1) *
      ((∑ j, a j)+a i*(((i.val : E)-z 1)/a i))^l) = starBlock z k l := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h0 : ∑ i, a i = z 1 := by simpa using hm 0 (Nat.zero_le _)
  simp only [Nat.succ_sub_one, starBlock, shiftedMoment a (fun i => (i.val : E)) _ h0]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [hm (k-j+l) (by omega), show k-j+l+1 = k+1+l-j by omega]

private theorem component_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    {part : Multiset ℕ} (hp : part ∈ cutShapes G) {n : ℕ} (hn : n ∈ part) :
    0 < n ∧ n ≤ Fintype.card V := by
  obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨_,hc,rfl⟩ := Multiset.mem_map.mp hn
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hc
  exact ⟨card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩, card_le_univ _⟩

/-- The ordinary cut table with the inverse star substitution at each part. -/
def ordinaryAtStars {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (z : ℕ → R) : R :=
  ((cutShapes G).map (fun part => (part.map (fun n => starBlock z n 0)).prod)).sum

/-- The full ordinary cut table of a leaf-extended tree, evaluated in any
independent star coordinates, equals the product of the alternating star
blocks over each genuine retained core forest, summed over all such forests. -/
theorem ordinaryAtStars_attach (T : SimpleGraph U) (p : L → U)
    (ht : (attachLeaves T p).IsTree) (z : ℕ → E) :
    ordinaryAtStars (attachLeaves T p) z = coreSum T p (starBlock z) := by
  let N := Fintype.card U + Fintype.card L
  obtain ⟨a,ha⟩ := moment_exists N z
  let b := fun i : Fin (N+1) => ((i.val : E)-z 1)/a i
  have hc : T.IsAcyclic := by
    let e : T ↪g attachLeaves T p :=
      { toFun := Sum.inl, inj' := Sum.inl_injective, map_rel_iff' := Iff.rfl }
    exact fun _ w hw => ht.IsAcyclic (w.map e.toHom) ((Walk.map_isCycle_iff_of_injective e.injective).mpr hw)
  calc
    _ = spinEval (attachLeaves T p) a b := by
      rw [spinEval_cutShapes _ ht]
      unfold ordinaryAtStars
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro part hpart
      apply congrArg Multiset.prod
      apply Multiset.map_congr rfl
      intro n hn
      obtain ⟨hpos,hbound⟩ := component_bounds _ hpart hn
      rw [Fintype.card_sum] at hbound
      simpa only [pow_zero, mul_one, b] using
        (starMoment z a ha n 0 hpos (by dsimp [N]; omega)).symm
    _ = _ := by
      rw [spin_eq_coreSum T hc]
      apply coreSum_congr
      intro k l hk hku hlu
      exact starMoment z a ha k l hk (by dsimp [N]; omega)

variable {V : Type*} [Fintype V]

/-- The same formula for the actual nonleaf-induced core of the input tree.
No root, displayed core, or attached-leaf description is supplied as data. -/
theorem ordinaryAtStars_pruned (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsTree)
    (hn : 2 < Fintype.card V) (z : ℕ → E) :
    ordinaryAtStars G z = coreSum (prunedGraph G) (originalParent G hG.isConnected hn) (starBlock z) := by
  let e := pruningIso G hG.isConnected hn
  have ht : (attachLeaves (prunedGraph G) (originalParent G hG.isConnected hn)).IsTree :=
    ⟨e.connected_iff.mpr hG.isConnected, fun _ w hw =>
      hG.IsAcyclic (w.map e.toHom) ((Walk.map_isCycle_iff_of_injective e.injective).mpr hw)⟩
  have eqn := cutShapes_eq_of_signedPowerCoeff_eq
    (signedPowerCoeff_eq_of_ordinaryCSFEq ht hG (ordinaryCSFEq_of_iso e))
  rw [← ordinaryAtStars_attach _ _ ht, ordinaryAtStars, ordinaryAtStars, eqn]

variable {S : Type*} [CommRing S]

private theorem map_starBlock (f : R →+* S) (z : ℕ → R) (k l : ℕ) :
    f (starBlock z k l) = starBlock (f ∘ z) k l := by
  simp [starBlock, Function.comp_def]

private theorem map_ordinaryAtStars (f : R →+* S) (G : SimpleGraph V) [Fintype G.edgeSet]
    (z : ℕ → R) : f (ordinaryAtStars G z) = ordinaryAtStars G (f ∘ z) := by
  simp only [ordinaryAtStars, map_multiset_sum, Multiset.map_map, Function.comp_def,
    map_multiset_prod, map_starBlock]

private theorem map_coreSum (f : R →+* S) (T : SimpleGraph U) (p : L → U) (z : ℕ → R) :
    f (coreSum T p (starBlock z)) = coreSum T p (starBlock (f ∘ z)) := by
  simp only [coreSum, blocks, map_sum, map_prod, map_starBlock]

/-- Coefficientwise identity in independent variables indexed by star orders. -/
theorem starPolynomial_pruned (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsTree)
    (hn : 2 < Fintype.card V) :
    ordinaryAtStars G (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) =
      coreSum (prunedGraph G) (originalParent G hG.isConnected hn) (starBlock MvPolynomial.X) := by
  apply MvPolynomial.funext
  intro x
  rw [map_ordinaryAtStars, map_coreSum]
  exact ordinaryAtStars_pruned _ hG hn _

/-- Equality of the defining ordinary chromatic symmetric functions forces
equality of the entire real pruned-forest polynomial in independent star
coordinates, with no relation or labeling assumed between the two cores. -/
theorem pruned_starPolynomial_eq_of_ordinaryCSFEq {W : Type*} [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [Fintype G.edgeSet] [Fintype H.edgeSet] (g : G.IsTree) (h : H.IsTree)
    (ng : 2 < Fintype.card V) (nh : 2 < Fintype.card W) (hx : OrdinaryCSFEq G H) :
    coreSum (prunedGraph G) (originalParent G g.isConnected ng)
      (starBlock (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)) =
    coreSum (prunedGraph H) (originalParent H h.isConnected nh) (starBlock MvPolynomial.X) := by
  rw [← starPolynomial_pruned G g ng, ← starPolynomial_pruned H h nh, ordinaryAtStars,
    ordinaryAtStars, cutShapes_eq_of_signedPowerCoeff_eq (signedPowerCoeff_eq_of_ordinaryCSFEq g h hx)]

end
end DiameterSix.CoreStarCuts
