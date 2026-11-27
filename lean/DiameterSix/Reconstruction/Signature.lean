import DiameterSix.Reconstruction.SignatureFibres
import DiameterSix.Reduction

/-! Assemble the actual shell signature using the same geometric fibres that
occur in the Steiner invariant. The decomposition allows direct leaves at any
site, and specializes to an unlabelled sum of shallow and deep contributions
when all the internal sites are bare. -/

namespace DiameterSix
open Classical Finset SimpleGraph Assembly LevelsSteiner LevelsMarkings BareComparison
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

abbrev CenterLeaf (s : Levels A B C) := {a : A // ¬∃ b, s.parent₂ b = a}

abbrev WingLeaf (s : Levels A B C) (a : A) :=
  {b : B // s.parent₂ b = a ∧ ¬∃ c, s.parent₃ c = b}

private def firstSplit (s : Levels A B C) :
    CenterLeaf s ⊕ (Shallow s ⊕ DeepWing s) ≃ A where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  invFun a := if h : a ∈ deep s then .inr (.inr ⟨a,h⟩)
    else if k : ∃ b, s.parent₂ b = a then .inr (.inl ⟨a,h,k⟩) else .inl ⟨a,k⟩
  left_inv := by
    rintro (a | (a | a))
    · have hd : a.val ∉ deep s := by
        intro h
        obtain ⟨c,_,hc⟩ := mem_image.mp h
        exact a.property ⟨s.parent₃ c,hc⟩
      simp [hd,a.property]
    · simp [a.property.1,a.property.2]
    · simp [a.property]
  right_inv := by intro a; dsimp only; split_ifs <;> rfl

private def secondSplit (s : Levels A B C) (a : A) :
    WingLeaf s a ⊕ WingEnd s a ≃ {b : B // s.parent₂ b = a} where
  toFun := Sum.elim (fun b => ⟨b.val,b.property.1⟩) (fun b => ⟨b.val,b.property.1⟩)
  invFun b := if h : ∃ c, s.parent₃ c = b.val then .inr ⟨b.val,b.property,h⟩
    else .inl ⟨b.val,b.property,h⟩
  left_inv := by rintro (b | b) <;> simp [b.property.2]
  right_inv := by intro b; dsimp only; split_ifs <;> rfl

private theorem bag_sum {I J D : Type*} [Fintype I] [Fintype J] (f : I ⊕ J → D) :
    univ.val.map f = univ.val.map (fun i : I => f (.inl i)) +
      univ.val.map (fun j : J => f (.inr j)) :=
  Multiset.map_disjSum f

omit [Fintype A] [Fintype B] in
private theorem terminal_zero (s : Levels A B C) (b : B) (h : ¬∃ c, s.parent₃ c = b) :
    s.terminalCount b = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun c => h ⟨c.val,c.property⟩⟩

omit [Fintype A] [Fintype B] in
private theorem terminal_pos (s : Levels A B C) (b : B) (h : ∃ c, s.parent₃ c = b) :
    0 < s.terminalCount b := by
  obtain ⟨c,hc⟩ := h
  exact Fintype.card_pos_iff.mpr ⟨⟨c,hc⟩⟩

omit [Fintype A] in
private theorem leaf_branch (s : Levels A B C) (a : CenterLeaf s) :
    s.branch a.val = 0 := by
  haveI : IsEmpty {b : B // s.parent₂ b = a.val} :=
    ⟨fun b => a.property ⟨b.val,b.property⟩⟩
  change (univ : Finset {b : B // s.parent₂ b = a.val}).val.map _ = 0
  simp

omit [Fintype A] in
private theorem shallow_branch (s : Levels A B C) (a : Shallow s) :
    s.branch a.val = Multiset.replicate (childCount s a.val - 1 + 1) 0 := by
  have hz (b : {b : B // s.parent₂ b = a.val}) : s.terminalCount b.val = 0 := by
    apply terminal_zero
    rintro ⟨c,hc⟩
    exact a.property.1 (mem_image.mpr ⟨c,mem_univ _,(congrArg s.parent₂ hc).trans b.property⟩)
  have hp : 0 < childCount s a.val := by
    obtain ⟨b,hb⟩ := a.property.2
    exact Fintype.card_pos_iff.mpr ⟨⟨b,hb⟩⟩
  change univ.val.map (fun b : {b : B // s.parent₂ b = a.val} => s.terminalCount b.val) = _
  simp only [hz, Multiset.map_const', ← Finset.card_def, card_univ]
  rw [Nat.sub_add_cancel (by omega)]
  rfl

omit [Fintype A] in
/-- Each direct leaf at a branch contributes zero. Each distinct cluster of
encoded order j contributes the positive entry j+1. -/
theorem branch_eq_leaf_count_and_pool (s : Levels A B C) (a : A) :
    s.branch a = Multiset.replicate (Fintype.card (WingLeaf s a)) 0 +
      (wingPool s a).map Nat.succ := by
  change univ.val.map (fun b : {b : B // s.parent₂ b = a} => s.terminalCount b.val) = _
  rw [← bag_reindex (secondSplit s a),bag_sum]
  change univ.val.map (fun b : WingLeaf s a => s.terminalCount b.val) +
    univ.val.map (fun b : WingEnd s a => s.terminalCount b.val) = _
  have hz (b : WingLeaf s a) := terminal_zero s b.val b.property.2
  have hp (b : WingEnd s a) :
      (s.terminalCount b.val - 1).succ = s.terminalCount b.val := by
    have := terminal_pos s b.val b.property.2
    omega
  simp only [hz,Multiset.map_const',← Finset.card_def,card_univ,wingPool,
    Multiset.map_map,Function.comp_def,hp]

/-- Full geometric parameters, including direct leaves on mixed wings. -/
def parametersOfLevels (s : Levels A B C) : Parameters where
  directLeaves := Fintype.card (CenterLeaf s)
  clusters := centralPool s
  wings := univ.val.map fun a : DeepWing s =>
    ⟨Fintype.card (WingLeaf s a.val), wingPool s a.val⟩

theorem signature_eq_parameters (s : Levels A B C) :
    s.signature = (parametersOfLevels s).signature := by
  change univ.val.map s.branch = _
  rw [← bag_reindex (firstSplit s), bag_sum, bag_sum]
  change univ.val.map (fun a : CenterLeaf s => s.branch a.val) +
    (univ.val.map (fun a : Shallow s => s.branch a.val) +
      univ.val.map (fun a : DeepWing s => s.branch a.val)) = _
  simp only [leaf_branch, shallow_branch,Parameters.signature,parametersOfLevels,
    centralPool_eq_shallowPool,shallowPool,Multiset.map_const',← Finset.card_def,card_univ,
    Multiset.map_map,Function.comp_def,add_assoc]
  rw [show (fun a : DeepWing s => s.branch a.val) = (fun a : DeepWing s =>
      Multiset.replicate (Fintype.card (WingLeaf s a.val)) 0 + (wingPool s a.val).map Nat.succ)
    from funext (fun a => branch_eq_leaf_count_and_pool s a.val)]

/-- For the all-bare subfamily the two unlabelled Steiner pools suffice to
assemble the entire true three-level signature. -/
theorem signature_eq_of_bare (s : Levels A B C) (h : BareLevels s) :
    s.signature =
      (centralPool s).map (fun j => Multiset.replicate (j+1) 0) +
      (deepPools s).map (fun W => W.map Nat.succ) := by
  have hz : Fintype.card (CenterLeaf s) = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun a => a.property (h.1 a.val)⟩
  have hw (a : DeepWing s) : Fintype.card (WingLeaf s a.val) = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun b => b.property.2
      (h.2 b.val (by rw [b.property.1]; exact a.property))⟩
  simp only [signature_eq_parameters, Parameters.signature, parametersOfLevels, hz,
    Multiset.replicate_zero, zero_add, Multiset.map_map, Function.comp_def, hw,
    deepPools_eq_wingPools]

private theorem classifiedTop_cast {b c : ℕ} (h : b = c) (f : Fin c → Multiset ℕ) :
    StarBlocks.classifiedTop (fun i : Fin b => f (finCongr h i)) =
      StarBlocks.classifiedTop f := by
  subst c
  rfl

variable {A' B' C' : Type*} [Fintype A'] [Fintype B'] [Fintype C']

/-- Compare the actual sites after matching only their number. The extremal
Steiner coefficients used internally are determined by the ordinary CSF. -/
theorem signature_from_bare_top (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (hx : Graph.OrdinaryCSFEq s.graph t.graph)
    (hs : BareLevels s) (ht : BareLevels t)
    (total : centralPool s + (deepPools s).sum = centralPool t + (deepPools t).sum)
    (top : levelsClassifiedTop s = levelsClassifiedTop t) : s.signature = t.signature := by
  have hb : siteCount s = siteCount t := by
    simpa only [siteCount,Fintype.card_coe] using deep_card_eq_of_ordinaryCSFEq s t hd hx
  let F := sitePool s
  let G := fun i : Fin (siteCount s) => sitePool t (finCongr hb i)
  have hG : univ.val.map G = deepPools t := bag_reindex (finCongr hb) (sitePool t)
  have top' : StarBlocks.classifiedTop F = StarBlocks.classifiedTop G :=
    top.trans (classifiedTop_cast hb (sitePool t)).symm
  obtain ⟨wings, center⟩ := recover_remaining_on_levels s t hd hx 0 (by simp) F G
    (by simp [F,deepPools,sitePool]) (by simpa using hG.symm) total top'
  have wings' : deepPools s = deepPools t := wings.trans hG
  rw [signature_eq_of_bare s hs, signature_eq_of_bare t ht, center, wings']

end
end DiameterSix
