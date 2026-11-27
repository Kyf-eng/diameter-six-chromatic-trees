import DiameterSix.ColorSeparation

/-! # Color activities and monochromatic edge interactions

For a tree, the ordinary cut partitions evaluate a general finite-color
spin model: each vertex of color i contributes aᵢ; an edge whose endpoints
have color i contributes 1+bᵢ. Heterochromatic edges contribute one. -/

noncomputable section
open Classical Finset SimpleGraph
namespace DiameterSix.Graph

variable {V K R : Type*} [Fintype V] [Fintype K] [CommRing R]

def spinEval (G : SimpleGraph V) [Fintype G.edgeSet] (a b : K → R) : R :=
  ∑ c : V → K, (∏ v, a (c v)) *
    ∏ e ∈ G.edgeFinset, (1 + if (e.map c).IsDiag then b (c e.out.1) else 0)

/-- A monochromatic forest component of order j contributes aᵢʲ bᵢ^(j−1)
for each choice of color i. -/
theorem spin_components (T : SimpleGraph V) (ht : T.IsAcyclic) (a b : K → R) :
    (∑ c : V → K, if ∀ u v, T.Adj u v → c u = c v then
       (∏ v, a (c v)) * ∏ e ∈ T.edgeFinset, b (c e.out.1) else 0) =
    ((componentSizes T).map (fun n => ∑ i, a i^n * b i^(n-1))).prod := by
  classical
  let f := T.connectedComponentMk
  let vs := fun C => (univ.filter (fun u => f u = C)).card
  let es := fun C => (T.edgeFinset.filter (fun e => f e.out.1 = C)).card
  have hnum (C : T.ConnectedComponent) : vs C - 1 = es C := by
    have hh := component_edge_card_add_one T ht C
    change es C + 1 = vs C at hh
    omega
  have sur : Function.Surjective f := Quot.mk_surjective
  letI : Fintype T.ConnectedComponent := Fintype.ofSurjective f sur
  have him : univ.image f = univ := image_univ_of_surjective sur
  symm
  calc
    _ = ∏ C : T.ConnectedComponent, ∑ i, a i^(vs C) * b i^(vs C-1) := by
      change (((univ.image f).val.map vs).map _).prod = _
      rw [him, Multiset.map_map]
      rfl
    _ = ∑ g : T.ConnectedComponent → K, ∏ C, a (g C)^(vs C) * b (g C)^(vs C-1) :=
      Fintype.prod_sum _
    _ = ∑ g : T.ConnectedComponent → K, (∏ v, a (g (f v))) *
          ∏ e ∈ T.edgeFinset, b (g (f e.out.1)) := by
      apply sum_congr rfl
      intro g _
      simp_rw [hnum, prod_mul_distrib]
      have hv := prod_fiberwise_of_maps_to' (s := univ) (t := univ)
        (g := f) (fun i _ => mem_univ _) (fun C => a (g C))
      have he := prod_fiberwise_of_maps_to' (s := T.edgeFinset) (t := univ)
        (g := fun e => f e.out.1) (fun _ _ => mem_univ _) (fun C => b (g C))
      exact congrArg₂ (· * ·) (by simpa [vs] using hv) (by simpa [es] using he)
    _ = _ := sum_component_colorings T
      (fun c => (∏ v, a (c v)) * ∏ e ∈ T.edgeFinset, b (c e.out.1))

/-- A spin evaluation on the actual tree is an ordinary cut-partition
substitution, with no chosen root and no additional marked input. -/
theorem spinEval_cutShapes (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsTree) (a b : K → R) :
    spinEval G a b =
      ((cutShapes G).map (fun p => (p.map (fun n => ∑ i, a i^n * b i^(n-1))).prod)).sum := by
  classical
  let E := G.edgeFinset
  let mono := fun (c : V → K) (e : Sym2 V) => (e.map c).IsDiag
  let active := fun c : V → K => ∏ v, a (c v)
  let interaction := fun (c : V → K) (e : Sym2 V) => if mono c e then b (c e.out.1) else 0
  let H := fun F : Finset (Sym2 V) => fromEdgeSet (F : Set (Sym2 V))
  let factor := fun n : ℕ => ∑ i, a i ^ n * b i ^ (n-1)
  have inner (F : Finset (Sym2 V)) (hF : F ⊆ E) :
      (∑ c : V → K, active c * ∏ e ∈ F, interaction c e) =
      ((componentSizes (H F)).map factor).prod := by
    have eQ (et : Fintype (H F).edgeSet) : @SimpleGraph.edgeFinset V (H F) et = F := by
      ext e
      simp only [H, mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_diff, Finset.mem_coe,
        Set.mem_setOf_eq, and_iff_left_iff_imp]
      exact fun he => not_isDiag_of_mem_edgeFinset (hF he)
    have sub : H F ≤ G := by
      change fromEdgeSet (F : Set (Sym2 V)) ≤ G
      rw [← delete_complement_eq_retained F hF]
      exact G.deleteEdges_le _
    have ac : (H F).IsAcyclic := fun _ p hp => hG.IsAcyclic (p.mapLe sub) (hp.mapLe sub)
    rw [← spin_components (H F) ac a b, eQ]
    apply sum_congr rfl
    intro c _
    have eqm : (∀ e ∈ F, mono c e) ↔ ∀ u v, (H F).Adj u v → c u = c v := by
      conv_lhs => rw [← eQ (inferInstance : Fintype (H F).edgeSet)]
      simp [Sym2.forall, mono]
    by_cases hm : ∀ e ∈ F, mono c e
    · rw [if_pos (eqm.mp hm)]
      apply congrArg (active c * ·)
      exact prod_congr rfl (fun e he => if_pos (hm e he))
    · rw [if_neg (fun hc => hm (eqm.mpr hc))]
      push_neg at hm
      obtain ⟨e,he,hm⟩ := hm
      rw [prod_eq_zero he (show interaction c e = 0 from if_neg hm), mul_zero]
  calc
    _ = ∑ c : V → K, ∑ F ∈ E.powerset, active c * ∏ e ∈ F, interaction c e := by
      unfold spinEval
      apply sum_congr rfl
      intro c _
      change active c * ∏ e ∈ E, (1 + interaction c e) = _
      rw [prod_one_add, mul_sum]
    _ = ∑ F ∈ E.powerset, ((componentSizes (H F)).map factor).prod := by
      rw [sum_comm]
      exact sum_congr rfl (fun F hF => inner F (mem_powerset.mp hF))
    _ = ∑ D ∈ E.powerset, ((componentSizes (G.deleteEdges (↑D))).map factor).prod := by
      apply sum_bij (fun F _ => E \ F)
      · intro F _
        exact mem_powerset.mpr sdiff_subset
      · intro F hF F' hF' he
        simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hF),
          Finset.sdiff_sdiff_eq_self (mem_powerset.mp hF')] using congrArg (fun a => E \ a) he
      · intro D hD
        exact ⟨E \ D, mem_powerset.mpr sdiff_subset, Finset.sdiff_sdiff_eq_self (mem_powerset.mp hD)⟩
      · intro F hF
        rw [show G.deleteEdges (↑(E \ F)) = H F from delete_complement_eq_retained F (mem_powerset.mp hF)]
    _ = _ := by
      simp only [cutShapes, sum_eq_multiset_sum, Multiset.map_map]
      rfl

theorem spinEval_eq_of_ordinaryCSFEq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {T : SimpleGraph W} [Fintype G.edgeSet] [Fintype T.edgeSet]
    (hG : G.IsTree) (hT : T.IsTree) (h : OrdinaryCSFEq G T) (a b : K → R) :
    spinEval G a b = spinEval T a b := by
  rw [spinEval_cutShapes G hG, spinEval_cutShapes T hT,
    cutShapes_eq_of_signedPowerCoeff_eq (signedPowerCoeff_eq_of_ordinaryCSFEq hG hT h)]

/-- Summation over a single leaf with fixed parent color. -/
theorem sum_leaf_activity (a b : K → R) (c : K) :
    (∑ i, a i * (1 + if i = c then b c else 0)) = (∑ i, a i) + a c * b c := by
  classical
  simp [mul_add, mul_ite, sum_add_distrib]

/-- Independent pendant leaves multiply the leaf factor, also for zero leaves. -/
theorem sum_pendant_activities (a b : K → R) (c : K) (l : ℕ) :
    (∑ colors : Fin l → K, ∏ j, a (colors j) * (1 + if colors j = c then b c else 0)) =
    ((∑ i, a i) + a c * b c)^l := by
  classical
  rw [← Fintype.prod_sum (fun (_ : Fin l) (i : K) => a i * (1 + if i = c then b c else 0))]
  simp [sum_leaf_activity]

private theorem part_pos (G : SimpleGraph V) [Fintype G.edgeSet]
    {p : Multiset ℕ} (hp : p ∈ cutShapes G) {n : ℕ} (hn : n ∈ p) : 0 < n := by
  classical
  obtain ⟨D, _, rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hn
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hC
  exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩

section Spectral
variable {F : Type*} [Field F]

/-- The specialization used by the three-color projection. Its one-block
substitution is precisely the activity times the shifted spectral parameter
to the order minus one. -/
theorem spin_spectral_substitution (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsTree)
    (a u : K → F) (ha : ∀ i, a i ≠ 0) :
    spinEval G a (fun i => (u i - ∑ k, a k) / a i) =
      ((cutShapes G).map (fun p => (p.map (fun n =>
        ∑ i, a i * (u i - ∑ k, a k)^(n-1))).prod)).sum := by
  classical
  rw [spinEval_cutShapes G hG]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro p hp
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro n hn
  have hpos := part_pos G hp hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  apply sum_congr rfl
  intro i _
  simp only [Nat.succ_sub_one, pow_succ (a i), div_pow]
  field_simp [ha i]
  ring

/-- The spectral choice of the interaction gives exactly u(c) per
independent pendant leaf whose parent has the fixed color c. -/
theorem sum_pendant_spectral (a u : K → F) (ha : ∀ i, a i ≠ 0) (c : K) (l : ℕ) :
    (∑ colors : Fin l → K, ∏ j, a (colors j) *
      (1 + if colors j = c then (u c - ∑ i, a i) / a c else 0)) = u c ^ l := by
  rw [sum_pendant_activities a (fun i => (u i - ∑ k, a k) / a i)]
  congr 1
  field_simp [ha c]

end Spectral

end DiameterSix.Graph
