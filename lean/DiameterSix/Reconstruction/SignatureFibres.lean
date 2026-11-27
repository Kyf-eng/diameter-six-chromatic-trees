import DiameterSix.Reconstruction.SignatureBase

/-! Identify the cluster keys of the unrooted Steiner observation with vertices
in the three shells. All reindexings act on individual occurrences. -/

namespace DiameterSix
open Classical Finset Assembly LevelsSteiner LevelsMarkings BareComparison
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Reindex a multiset of values along a bijection of its finite occurrences. -/
theorem bag_reindex {I J D : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (f : J → D) :
    univ.val.map (fun i => f (e i)) = univ.val.map f := by
  rw [← Multiset.map_univ_val_equiv e]
  simp only [Multiset.map_map, Function.comp_def]

private def shallowKey (s : Levels A B C) (a : Shallow s) : Cluster s := by
  refine ⟨some (.inl a.val), ?_⟩
  obtain ⟨b,hb⟩ := a.property.2
  exact ⟨.inr (.inr (.inl b)), by simpa only [eligible, hb] using a.property.1,
    by simp [clusterKey, hb]⟩

private def endKey (s : Levels A B C) (b : B) (hb : ∃ c, s.parent₃ c = b) :
    Cluster s := by
  refine ⟨some (.inr b), ?_⟩
  obtain ⟨c,hc⟩ := hb
  exact ⟨.inr (.inr (.inr c)), True.intro, by simp [clusterKey,hc]⟩

private def shallowAt (s : Levels A B C) (a : Shallow s) : At s none :=
  ⟨shallowKey s a, rfl⟩

omit [Fintype A] [Fintype B] in
private theorem deepAt_of_end (s : Levels A B C) (b : B)
    (h : ∃ c, s.parent₃ c = b) : s.parent₂ b ∈ deep s := by
  obtain ⟨c,hc⟩ := h
  exact mem_image.mpr ⟨c,mem_univ _,congrArg s.parent₂ hc⟩

private def wingAt (s : Levels A B C) (a : DeepWing s) (b : WingEnd s a.val) :
    At s (some (Fintype.equivFin (DeepWing s) a)) := by
  refine ⟨endKey s b.val b.property.2, ?_⟩
  have hb := deepAt_of_end s b.val b.property.2
  simp [endKey, site, hb, Subtype.ext_iff, b.property.1]

/-- Eligible shallow clusters correspond to the separate level-one cluster
centres, including multiple centres having equal order. -/
def shallowEquivAt (s : Levels A B C) : Shallow s ≃ At s none := by
  refine Equiv.ofBijective (shallowAt s) ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (Sum.inl.inj (Option.some.inj (congrArg (fun x : At s none => x.val.val) h)))
  · rintro ⟨⟨k,⟨v,he,hk⟩⟩,hw⟩
    subst k
    rcases v with ⟨⟩ | (a | (b | c))
    · contradiction
    · contradiction
    · exact ⟨⟨s.parent₂ b, he, b, rfl⟩, Subtype.ext (Subtype.ext rfl)⟩
    · have hd := deepAt_of_end s (s.parent₃ c) ⟨c,rfl⟩
      simp [site,clusterKey,hd] at hw

/-- The fibre at a numbered deep site enumerates exactly that wing's
level-two cluster centres. -/
def wingEquivAt (s : Levels A B C) (a : DeepWing s) :
    WingEnd s a.val ≃ At s (some (Fintype.equivFin (DeepWing s) a)) := by
  refine Equiv.ofBijective (wingAt s a) ⟨?_, ?_⟩
  · intro b b' h
    exact Subtype.ext (Sum.inr.inj (Option.some.inj
      (congrArg (fun x : At s (some (Fintype.equivFin (DeepWing s) a)) => x.val.val) h)))
  · rintro ⟨⟨k,⟨v,he,hk⟩⟩,hw⟩
    subst k
    rcases v with ⟨⟩ | (z | (b | c))
    · contradiction
    · contradiction
    · simp [site,clusterKey] at hw
    · have hd := deepAt_of_end s (s.parent₃ c) ⟨c,rfl⟩
      simp only [site,clusterKey,dif_pos hd,Option.some.injEq,Equiv.apply_eq_iff_eq,
        Subtype.ext_iff] at hw
      exact ⟨⟨s.parent₃ c, hw, c, rfl⟩, Subtype.ext (Subtype.ext rfl)⟩

private def shallowLeafEquiv (s : Levels A B C) (a : Shallow s) :
    {b : B // s.parent₂ b = a.val} ≃ Leaf s (shallowKey s a) := by
  let f (b : {b : B // s.parent₂ b = a.val}) : Leaf s (shallowKey s a) :=
    ⟨.inr (.inr (.inl b.val)), by simpa only [eligible, b.property] using a.property.1,
      congrArg (fun x : A => some (Sum.inl x : A ⊕ B)) b.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))))
  · rintro ⟨v,he,hk⟩
    rcases v with ⟨⟩ | (u | (b | c))
    · contradiction
    · contradiction
    · exact ⟨⟨b,Sum.inl.inj (Option.some.inj hk)⟩, Subtype.ext rfl⟩
    · cases hk

private def endLeafEquiv (s : Levels A B C) (b : B) (hb : ∃ c, s.parent₃ c = b) :
    {c : C // s.parent₃ c = b} ≃ Leaf s (endKey s b hb) := by
  let f (c : {c : C // s.parent₃ c = b}) : Leaf s (endKey s b hb) :=
    ⟨.inr (.inr (.inr c.val)), True.intro,
      congrArg (fun x : B => some (Sum.inr x : A ⊕ B)) c.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))))
  · rintro ⟨v,he,hk⟩
    rcases v with ⟨⟩ | (u | (z | c))
    · contradiction
    · contradiction
    · cases hk
    · exact ⟨⟨c,Sum.inr.inj (Option.some.inj hk)⟩, Subtype.ext rfl⟩

theorem centralPool_eq_shallowPool (s : Levels A B C) : centralPool s = shallowPool s := by
  rw [centralPool, ← bag_reindex (shallowEquivAt s)]
  unfold shallowPool
  apply congrArg (fun f : Shallow s → ℕ => univ.val.map f)
  funext a
  exact congrArg (· - 1) (Fintype.card_congr (shallowLeafEquiv s a)).symm

theorem sitePool_eq_wingPool (s : Levels A B C) (a : DeepWing s) :
    sitePool s (Fintype.equivFin (DeepWing s) a) = wingPool s a.val := by
  rw [sitePool, ← bag_reindex (wingEquivAt s a)]
  unfold wingPool
  apply congrArg (fun f : WingEnd s a.val → ℕ => univ.val.map f)
  funext b
  exact congrArg (· - 1) (Fintype.card_congr (endLeafEquiv s b.val b.property.2)).symm

theorem deepPools_eq_wingPools (s : Levels A B C) :
    deepPools s = univ.val.map (fun a : DeepWing s => wingPool s a.val) := by
  change univ.val.map (sitePool s) = _
  rw [← bag_reindex (Fintype.equivFin (DeepWing s))]
  simp only [sitePool_eq_wingPool]

private theorem sum_single_values {I D : Type*} [Fintype I] (f : I → D) :
    ∑ i, ({f i} : Multiset D) = univ.val.map f := by
  simpa only [Finset.sum, Multiset.map_map, Function.comp_def] using
    Multiset.sum_map_singleton (univ.val.map f)

/-- Forgetting all site labels gives one parameter per geometric cluster. -/
theorem totalPool_eq_clusters (s : Levels A B C) :
    centralPool s + (deepPools s).sum =
      univ.val.map (fun c : Cluster s => Fintype.card (Leaf s c) - 1) := by
  let q (c : Cluster s) := Fintype.card (Leaf s c) - 1
  calc
    _ = ∑ w : Site s, ∑ c : At s w, ({q c.val} : Multiset ℕ) := by
      rw [Fintype.sum_option]
      simp only [sum_single_values]
      rfl
    _ = ∑ x : (w : Site s) × At s w, ({q x.2.val} : Multiset ℕ) :=
      (Fintype.sum_sigma' _).symm
    _ = ∑ c : Cluster s, ({q c} : Multiset ℕ) :=
      (Equiv.sigmaFiberEquiv (site s)).sum_comp (fun c => ({q c} : Multiset ℕ))
    _ = _ := sum_single_values q

end
end DiameterSix
