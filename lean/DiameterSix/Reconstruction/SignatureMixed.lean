import DiameterSix.Reconstruction.Signature

/-! The same geometric assembly and Steiner inversion work with a mixture
of bare and leaf-adjacent wings. Each known wing includes its own direct
leaf count, so its pool stays paired with that count. -/

namespace DiameterSix
open Classical Finset Assembly LevelsSteiner LevelsMarkings BareComparison
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

abbrev LeafyWing (s : Levels A B C) :=
  {a : DeepWing s // 0 < Fintype.card (WingLeaf s a.val)}

abbrev BareWing (s : Levels A B C) :=
  {a : DeepWing s // ¬0 < Fintype.card (WingLeaf s a.val)}

def leafyWings (s : Levels A B C) : Multiset WingParameters :=
  univ.val.map fun i : LeafyWing s =>
    ⟨Fintype.card (WingLeaf s i.val.val), wingPool s i.val.val⟩

def bareWingPools (s : Levels A B C) : Multiset (Multiset ℕ) :=
  univ.val.map fun i : BareWing s => wingPool s i.val.val

omit [Fintype A] in
private theorem splitWings {D : Type*} (s : Levels A B C) (f : DeepWing s → D) :
    univ.val.map f = univ.val.map (fun a : LeafyWing s => f a.val) +
      univ.val.map (fun a : BareWing s => f a.val) := by
  let e := Equiv.sumCompl (fun a : DeepWing s => 0 < Fintype.card (WingLeaf s a.val))
  rw [← bag_reindex e]
  exact Multiset.map_disjSum (fun x => f (e x))

omit [Fintype A] in
theorem wingPool_ne_zero (s : Levels A B C) (a : DeepWing s) : wingPool s a.val ≠ 0 := by
  obtain ⟨c,_,hc⟩ := mem_image.mp a.property
  have hp : 0 < Fintype.card (WingEnd s a.val) :=
    Fintype.card_pos_iff.mpr ⟨⟨s.parent₃ c,hc,c,rfl⟩⟩
  exact Multiset.card_pos.mp (by simpa [wingPool,← Finset.card_def] using hp)

theorem deepPools_split (s : Levels A B C) :
    deepPools s = (leafyWings s).map WingParameters.clusters + bareWingPools s := by
  rw [deepPools_eq_wingPools,splitWings s]
  simp only [leafyWings,bareWingPools,Multiset.map_map,Function.comp_def]

theorem signature_eq_mixed (s : Levels A B C) :
    s.signature =
      Multiset.replicate (Fintype.card (CenterLeaf s)) 0 +
      (centralPool s).map (fun j => Multiset.replicate (j+1) 0) +
      (leafyWings s).map (fun w => Multiset.replicate w.directLeaves 0 + w.clusters.map Nat.succ) +
      (bareWingPools s).map (fun W => W.map Nat.succ) := by
  rw [signature_eq_parameters]
  unfold parametersOfLevels Parameters.signature
  rw [splitWings s]
  have h (a : BareWing s) : Fintype.card (WingLeaf s a.val.val) = 0 :=
    Nat.eq_zero_of_not_pos a.property
  simp only [Multiset.map_add,Multiset.map_map,Function.comp_def,h,Multiset.replicate_zero,
    zero_add,leafyWings,bareWingPools,add_assoc]

variable {A' B' C' : Type*} [Fintype A'] [Fintype B'] [Fintype C']

/-- Once the paired leafy-wing parameters and the classified layer on the
remaining bare wings are recovered, the true Steiner coefficients recover
both the centre pool and all missing wings also in the mixed case. -/
theorem signature_from_mixed_top {b : ℕ} (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (hx : Graph.OrdinaryCSFEq s.graph t.graph)
    (direct : Fintype.card (CenterLeaf s) = Fintype.card (CenterLeaf t))
    (leafy : leafyWings s = leafyWings t)
    (F G : Fin b → Multiset ℕ)
    (hs : bareWingPools s = univ.val.map F) (ht : bareWingPools t = univ.val.map G)
    (total : centralPool s + (deepPools s).sum = centralPool t + (deepPools t).sum)
    (top : StarBlocks.classifiedTop F = StarBlocks.classifiedTop G) :
    s.signature = t.signature := by
  let known := (leafyWings s).map WingParameters.clusters
  have hknown : ∀ H ∈ known, H ≠ 0 := by
    intro H hH
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hH
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hw
    exact wingPool_ne_zero s a.val
  obtain ⟨bare,center⟩ := recover_remaining_on_levels s t hd hx known hknown F G
    (by rw [deepPools_split,hs]) (by rw [deepPools_split,ht]; simp only [known,leafy]) total top
  rw [signature_eq_mixed s,signature_eq_mixed t,leafy,center,direct,hs,ht,bare]

end
end DiameterSix
