import DiameterSix.Reconstruction.CutsMixedCoefficient

/-! Remove the known factors at leafy wings and reindex the surviving trunk
edges by occurrences of bare wings. -/

namespace DiameterSix.Cuts
open Classical Finset Polynomial StarBlocks CoreStarCuts
open scoped Polynomial BigOperators
noncomputable section

variable {I D L B R : Type*} [Fintype I] [Fintype D] [Fintype L] [Fintype B] [CommSemiring R]

/-- Split a finite sum of trunk cuts by the positive roots that cannot be joined.
The equivalence labels each remaining wing once, independently of its pool. -/
theorem split_roots (P : Finset I) (e : B ≃ {i : I // i ∉ P}) (c : ℕ → R) (a b : I → R) :
    (∑ J : Finset I, if Disjoint J P then c J.card *
      ∏ i ∈ Jᶜ, (if i ∈ P then a i else b i) else 0) =
      (∏ i ∈ P, a i) * ∑ K : Finset B, c K.card * ∏ x ∈ Kᶜ, b (e x).val := by
  let emb : B ↪ I := e.toEmbedding.trans (Function.Embedding.subtype _)
  have outside (x : B) : emb x ∉ P := (e x).property
  have inverse (i : I) (hi : i ∉ P) : emb (e.symm ⟨i, hi⟩) = i :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have disj (K : Finset B) : Disjoint (K.map emb) P := by
    apply disjoint_left.mpr
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_map.mp hi
    exact outside x
  have preimage (J : Finset I) (hJ : Disjoint J P) : ∃ K : Finset B, K.map emb = J := by
    refine ⟨univ.filter (fun x => emb x ∈ J), ?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
      exact (mem_filter.mp hx).2
    · intro hi
      let x := e.symm ⟨i,disjoint_left.mp hJ hi⟩
      have hx : emb x = i := inverse i _
      exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx ▸ hi⟩,hx⟩
  have split (K : Finset B) : (K.map emb)ᶜ = P ∪ Kᶜ.map emb := by
    ext i
    by_cases hp : i ∈ P
    · simp [hp,disjoint_right.mp (disj K) hp]
    · let x := e.symm ⟨i,hp⟩
      have hx : emb x = i := inverse i hp
      rw [← hx]
      simp [outside]
  let f := fun J : Finset I => c J.card * ∏ i ∈ Jᶜ, (if i ∈ P then a i else b i)
  calc
    _ = ∑ J ∈ univ.filter (fun J : Finset I => Disjoint J P), f J := by rw [sum_filter]
    _ = ∑ K : Finset B, f (K.map emb) := by
      symm
      apply sum_bij (fun K _ => K.map emb)
      · exact fun K _ => mem_filter.mpr ⟨mem_univ _,disj K⟩
      · intro K _ K' _ hh
        exact (Finset.map_injective emb) hh
      · intro J hJ
        obtain ⟨K,hK⟩ := preimage J (mem_filter.mp hJ).2
        exact ⟨K,mem_univ _,hK⟩
      · exact fun _ _ => rfl
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro K _
      dsimp only [f]
      rw [card_map,split,prod_union (disj Kᶜ).symm,prod_map]
      rw [prod_congr rfl (fun i (hi : i ∈ P) => if_pos hi)]
      simp only [emb,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
        Function.Embedding.coe_subtype, (fun x => (e x).property),if_false]
      ring

def bareLine (site : D → Option I) (m : D → ℕ) (i : I) : StarRing :=
  singletonStar + C (((siteFamily site m i).map MvPolynomial.X).sum)

def positiveProduct (h : Option I → ℕ) : StarRing :=
  ∏ i ∈ positiveWings h, slot (h (some i)-1)

/-- The remaining expression contains only the numbered bare roots and their
own terminal multisets, for every direct leaf count at the centre. -/
theorem normalized_mixed_top (site : D → Option I) (p : L → Option I ⊕ D)
    (h : Option I → ℕ) (m : D → ℕ)
    (h₁ : ∀ a, (univ.filter fun l => p l = .inl a).card = h a)
    (h₂ : ∀ d, (univ.filter fun l => p l = .inr d).card = m d + 1)
    (e : B ≃ {i : I // i ∉ positiveWings h}) :
    (coreSum (core site) p (starBlock gradedSlot)).coeff (Fintype.card D + (positiveWings h).card + 1) =
      ((∏ d, slot (m d)) * positiveProduct h) *
        ∑ K : Finset B, (starBlock gradedSlot (K.card+1) (h none)).coeff 1 *
          ∏ x ∈ Kᶜ, bareLine site m (e x).val := by
  have arm (i : I) : armFactor site h m i =
      if i ∈ positiveWings h then slot (h (some i)-1) else bareLine site m i := by
    by_cases hi : h (some i) = 0 <;> simp [armFactor,bareLine,positiveWings,hi,Nat.pos_of_ne_zero]
  rw [mixed_core_top site p h m h₁ h₂]
  simp_rw [arm]
  rw [split_roots (positiveWings h) e (fun k => (starBlock gradedSlot (k+1) (h none)).coeff 1)
    (fun i => slot (h (some i)-1)) (bareLine site m),positiveProduct,mul_assoc]

/-- Bare centre with any number of leafy wings. Every leafy root factors out
with its actual weight. The remaining highest star layer is exactly the
polynomial needed by the Steiner inverse on the bare subfamily. -/
theorem mixed_bare_top {s : ℕ} (site : D → Option I) (p : L → Option I ⊕ D)
    (h : Option I → ℕ) (m : D → ℕ) (hc : h none = 0)
    (h₁ : ∀ a, (univ.filter fun l => p l = .inl a).card = h a)
    (h₂ : ∀ d, (univ.filter fun l => p l = .inr d).card = m d + 1)
    (e : Fin s ≃ {i : I // i ∉ positiveWings h}) :
    (coreSum (core site) p (starBlock gradedSlot)).coeff (Fintype.card D + (positiveWings h).card + 1) =
      ((∏ d, slot (m d)) * positiveProduct h) * classifiedTop (fun x => siteFamily site m (e x).val) := by
  rw [normalized_mixed_top site p h m h₁ h₂ e,hc,classifiedTop]
  apply congrArg (((∏ d, slot (m d)) * positiveProduct h) * ·)
  apply sum_congr rfl
  intro K _
  have hk : K.card ≤ s := by simpa using K.card_le_univ
  rw [starBlock_central hk]
  apply congrArg (bareBlock s K.card * ·)
  apply prod_congr _ (fun _ _ => rfl)
  ext
  simp

end
end DiameterSix.Cuts
