import DiameterSix.Reconstruction.CutsEdges
import DiameterSix.Reconstruction.CutsMixedModel

/-! The cut sum factored over the surviving trunk components.
All equalities concern the actual component vertex and original-leaf cardinalities. -/

namespace DiameterSix.Cuts
open Classical Finset SimpleGraph CoreStarCuts
open scoped BigOperators
noncomputable section

variable {I D L R W : Type*} [Fintype I] [Fintype D] [Fintype L] [Fintype W] [CommRing R]

private def countWhere {A : Type*} [Fintype A] (P : A → Prop) : ℕ :=
  (univ.filter P).card

private theorem count_filter {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    countWhere P = (univ.filter P).card := by
  unfold countWhere
  congr 1
  ext a
  simp

private theorem count_sum {A B : Type*} [Fintype A] [Fintype B] (P : A ⊕ B → Prop) :
    countWhere P = countWhere (fun a => P (.inl a)) + countWhere (fun b => P (.inr b)) := by
  simp only [countWhere, Finset.card_filter, Fintype.sum_sum_type]

private theorem count_congr {A : Type*} [Fintype A] {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) :
    countWhere P = countWhere Q := by
  rw [show P = Q from funext fun a => propext (h a)]

private theorem blocks_by_labels (site : D → Option I) (J : Finset I) (S : Finset D)
    (p : L → Option I ⊕ D) (f : ℕ → ℕ → R) :
    blocks (Forest site J S) p f = ∏ w : Labels J S,
      f (countWhere fun v => label site J S v = w) (countWhere fun l => label site J S (p l) = w) := by
  let H := Forest site J S
  let z := fun w => H.connectedComponentMk (representative J S w)
  change (∏ C ∈ univ.image H.connectedComponentMk, f
    (countWhere fun v => H.connectedComponentMk v = C)
    (countWhere fun l => H.connectedComponentMk (p l) = C)) = _
  symm
  apply prod_bij (fun w _ => z w)
  · exact fun w _ => mem_image.mpr ⟨representative J S w, mem_univ _, rfl⟩
  · intro a _ b _ h
    have fixed := (component_iff_label site J S (representative J S a) a).1 rfl
    exact fixed.symm.trans ((component_iff_label site J S (representative J S a) b).1 h)
  · intro C hC
    obtain ⟨v,_,rfl⟩ := mem_image.mp hC
    exact ⟨label site J S v, mem_univ _, ((component_iff_label site J S v _).2 rfl).symm⟩
  · intro w _
    exact congrArg₂ f (count_congr (fun v => (component_iff_label site J S v w).symm))
      (count_congr fun l => (component_iff_label site J S (p l) w).symm)

private theorem count_group (J : Finset I) (w : Group J) :
    countWhere (fun a => group J a = w) = base J w := by
  cases w with
  | none =>
    have h : univ.filter (fun a => group J a = none) = J.insertNone := by
      ext a
      cases a with
      | none => simp [group]
      | some i => by_cases hi : i ∈ J <;> simp [group, hi]
    exact (count_filter _).trans ((congrArg Finset.card h).trans J.card_insertNone)
  | some z =>
    have h : univ.filter (fun a => group J a = some z) = {some z.val} := by
      ext a
      cases a with
      | none => simp [group]
      | some i =>
        by_cases hi : i ∈ J
        · have hne : i ≠ z.val := by rintro rfl; exact z.property hi
          simp [group, hi, hne]
        · simp [group, hi, Subtype.ext_iff]
    exact (count_filter _).trans ((congrArg Finset.card h).trans (card_singleton _))

omit [Fintype I] [Fintype D] in
private theorem attached_iff (site : D → Option I) (J : Finset I) (S : Finset D) (d : D)
    (w : Group J) : label site J S (.inr d) = .inl w ↔ d ∈ S ∧ termSite site J d = w := by
  by_cases hd : d ∈ S <;> simp [label, hd]

omit [Fintype I] [Fintype D] in
private theorem detached_iff (site : D → Option I) (J : Finset I) (S : Finset D) (d : D)
    (c : {c : D // c ∉ S}) : label site J S (.inr d) = .inr c ↔ d = c.val := by
  by_cases hd : d ∈ S
  · have hn : d ≠ c.val := by rintro rfl; exact c.property hd
    simp [label, hd, hn]
  · simp [label, hd, Subtype.ext_iff]

/-- The actual retained terminal edges lying in one trunk component. -/
def localSet (t : D → W) (S : Finset D) (w : W) : Finset {d // t d = w} :=
  univ.filter fun d => d.val ∈ S

private def joined (t : D → W) (S : Finset D) (w : W) := S.filter fun d => t d = w

omit [Fintype W] in
private theorem local_map (t : D → W) (S : Finset D) (w : W) :
    (localSet t S w).map (Function.Embedding.subtype _) = joined t S w := by
  ext d
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp ha).2, a.property⟩
  · intro h
    obtain ⟨hs,hw⟩ := mem_filter.mp h
    exact mem_map.mpr ⟨⟨d,hw⟩,mem_filter.mpr ⟨mem_univ _, hs⟩,rfl⟩

private theorem trunk_vertices (site : D → Option I) (J : Finset I) (S : Finset D) (w : Group J) :
    countWhere (fun v => label site J S v = .inl w) =
      base J w + (localSet (termSite site J) S w).card := by
  rw [count_sum]
  congr 1
  · calc
      _ = countWhere (fun a => group J a = w) := count_congr
        (fun a => ⟨fun h => Sum.inl.inj h, fun h => congrArg Sum.inl h⟩)
      _ = _ := count_group J w
  · rw [← card_map (Function.Embedding.subtype _), local_map]
    unfold countWhere
    congr 1
    ext d
    simp [joined, attached_iff]

private theorem detached_vertices (site : D → Option I) (J : Finset I) (S : Finset D) (c : {c // c ∉ S}) :
    countWhere (fun v => label site J S v = .inr c) = 1 := by
  rw [count_sum]
  have h₁ : countWhere (fun a => label site J S (.inl a) = .inr c) = 0 := by
    simp [label, countWhere]
  rw [h₁, zero_add, count_congr (fun d => detached_iff site J S d c)]
  have eq : univ.filter (fun d : D => d = c.val) = {c.val} := by ext; simp
  exact (congrArg Finset.card eq).trans (card_singleton _)

private theorem detached_prod (t : D → W) (S : Finset D) (g : D → R) :
    (∏ d : {d // d ∉ S}, g d.val) = ∏ w, ∏ d ∈ (localSet t S w)ᶜ, g d.val := by
  let h (d : D) : R := if d ∉ S then g d else 1
  calc
    _ = ∏ d, h d := by
      have he : (Sᶜ : Finset D) = univ.filter (fun d => d ∉ S) := by ext; simp
      rw [← Finset.prod_subtype (Sᶜ : Finset D) (fun _ => mem_compl) g, he, prod_filter]
    _ = ∏ w, ∏ d : {d // t d = w}, h d.val := (Fintype.prod_fiberwise t h).symm
    _ = _ := by
      apply prod_congr rfl
      intro w _
      have he : (localSet t S w)ᶜ = univ.filter (fun d : {d // t d = w} => d.val ∉ S) := by
        ext; simp [localSet]
      rw [he, prod_filter]

/-- Independent choices in the fibres give each concrete terminal-edge subset once. -/
def sections (t : D → W) : Finset D ≃ ((w : W) → Finset {d // t d = w}) where
  toFun S := localSet t S
  invFun Q := univ.filter fun d => (⟨d, rfl⟩ : {d' // t d' = t d}) ∈ Q (t d)
  left_inv S := by ext d; simp [localSet]
  right_inv Q := by
    funext w
    ext ⟨d, hd⟩
    subst w
    simp [localSet]

private theorem parent_partition {U K : Type*} [Fintype U] (p : L → U)
    (a : U → K) (w : K) :
    countWhere (fun l => a (p l) = w) = ∑ v, if a v = w then countWhere (fun l => p l = v) else 0 := by
  let T := univ.filter (fun v => a v = w)
  calc
    _ = countWhere (fun l => p l ∈ T) := count_congr fun l => by simp only [T, mem_filter, mem_univ, true_and]
    _ = (univ.filter fun l => p l ∈ T).card := count_filter _
    _ = ∑ v ∈ T, (univ.filter fun l => p l = v).card :=
      (sum_card_fiberwise_eq_card_filter _ _ _).symm
    _ = ∑ v ∈ T, countWhere (fun l => p l = v) :=
      sum_congr rfl fun v _ => (count_filter (fun l => p l = v)).symm
    _ = _ := by rw [show T = univ.filter (fun v => a v = w) from rfl, sum_filter]

private theorem labelled_mass (site : D → Option I) (J : Finset I) (S : Finset D)
    (p : L → Option I ⊕ D) (h : Option I → ℕ) (m : D → ℕ)
    (h₁ : ∀ a, countWhere (fun l => p l = .inl a) = h a)
    (h₂ : ∀ d, countWhere (fun l => p l = .inr d) = m d + 1) (w : Group J) :
    countWhere (fun l => label site J S (p l) = .inl w) =
    directAt h J w + ∑ d ∈ localSet (termSite site J) S w, (m d.val + 1) := by
  rw [parent_partition p (label site J S) (.inl w), Fintype.sum_sum_type]
  simp only [h₁, h₂]
  apply congrArg₂ (· + ·)
  · unfold directAt
    apply sum_congr rfl
    intro a _
    by_cases ha : group J a = w <;> simp [label, ha]
  · let t := termSite site J
    calc
      _ = ∑ d ∈ joined t S w, (m d + 1) := by
        have hx : joined t S w = univ.filter (fun d => d ∈ S ∧ t d = w) := by ext d; simp [joined]
        rw [hx, sum_filter]
        apply sum_congr rfl
        intro d _
        simp only [attached_iff, t]
      _ = _ := by rw [← local_map, sum_map]; rfl

omit [Fintype I] [Fintype D] in
private theorem detached_mass (site : D → Option I) (J : Finset I) (S : Finset D)
    (p : L → Option I ⊕ D) (m : D → ℕ)
    (h₂ : ∀ d, countWhere (fun l => p l = .inr d) = m d + 1) (c : {d // d ∉ S}) :
    countWhere (fun l => label site J S (p l) = .inr c) = m c.val + 1 := by
  apply Eq.trans _ (h₂ c.val)
  apply count_congr
  intro l
  cases hp : p l with
  | inl a => simp [label]
  | inr d => simpa only [Sum.inr.injEq] using detached_iff site J S d c

private theorem blocks_direct_groups (site : D → Option I) (J : Finset I) (S : Finset D)
    (p : L → Option I ⊕ D) (h : Option I → ℕ) (m : D → ℕ)
    (h₁ : ∀ a, countWhere (fun l => p l = .inl a) = h a)
    (h₂ : ∀ d, countWhere (fun l => p l = .inr d) = m d + 1) (f : ℕ → ℕ → R) :
    blocks (Forest site J S) p f = ∏ w : Group J,
      f (base J w + (localSet (termSite site J) S w).card)
        (directAt h J w + ∑ d ∈ localSet (termSite site J) S w, (m d.val + 1)) *
        ∏ d ∈ (localSet (termSite site J) S w)ᶜ, f 1 (m d.val + 1) := by
  rw [blocks_by_labels, Fintype.prod_sum_type]
  simp_rw [trunk_vertices, labelled_mass site J S p h m h₁ h₂, detached_vertices, detached_mass site J S p m h₂]
  rw [detached_prod (termSite site J) S (fun d => f 1 (m d + 1)), prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro w _
  apply prod_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_compl]

/-- Exact cut sum on the same genuine core when any of the centre and wing roots
may carry direct leaves. The two fibre counts are computed from the given parent map. -/
theorem coreSum_groups_with_direct (site : D → Option I) (p : L → Option I ⊕ D)
    (h : Option I → ℕ) (m : D → ℕ)
    (h₁ : ∀ a, (univ.filter fun l => p l = .inl a).card = h a)
    (h₂ : ∀ d, (univ.filter fun l => p l = .inr d).card = m d + 1) (f : ℕ → ℕ → R) :
    coreSum (core site) p f =
      ∑ J : Finset I, ∏ w : Group J,
        fibreSumAt (base J w) (directAt h J w) (fun d : Fibre site J w => m d.val) f := by
  rw [coreSum, sum_retained]
  apply sum_congr rfl
  intro J _
  let t := termSite site J
  let term := fun (w : Group J) (Q : Finset (Fibre site J w)) =>
    f (base J w + Q.card) (directAt h J w + ∑ d ∈ Q, (m d.val + 1)) *
      ∏ d ∈ Qᶜ, f 1 (m d.val + 1)
  calc
    _ = ∑ S : Finset D, ∏ w, term w (sections t S w) := by
      apply sum_congr rfl
      exact fun S _ => blocks_direct_groups site J S p h m
        (fun a => (count_filter _).trans (h₁ a)) (fun d => (count_filter _).trans (h₂ d)) f
    _ = ∑ Q : ((w : Group J) → Finset (Fibre site J w)), ∏ w, term w (Q w) :=
      (sections t).sum_comp (fun Q => ∏ w, term w (Q w))
    _ = ∏ w, ∑ Q, term w Q := (Fintype.prod_sum _).symm
    _ = ∏ w : Group J, fibreSumAt (base J w) (directAt h J w) (fun d : Fibre site J w => m d.val) f := by
      apply prod_congr rfl
      intro w _
      unfold fibreSumAt
      apply sum_congr rfl
      intro Q _
      dsimp only [term]
      congr 1
      apply prod_congr _ (fun _ _ => rfl)
      ext d
      simp only [mem_compl]

/-- Exact factorization of the sum over all genuine cuts in the bare-centre,
all-bare-wing case, for an arbitrary local component weight. -/
theorem coreSum_groups (site : D → Option I) (q : L → D) (m : D → ℕ)
    (hm : ∀ d, (univ.filter fun l => q l = d).card = m d + 1) (f : ℕ → ℕ → R) :
    coreSum (core site) (fun l => Sum.inr (q l)) f =
      ∑ J : Finset I, ∏ w : Group J, fibreSum (base J w) (fun d : Fibre site J w => m d.val) f := by
  let p : L → Option I ⊕ D := fun l => .inr (q l)
  have ht (a : Option I) : (univ.filter (fun l => p l = .inl a)).card = 0 := by simp [p]
  have hl (d : D) : (univ.filter (fun l => p l = .inr d)).card = m d + 1 := by
    simpa only [p, Sum.inr.injEq] using hm d
  rw [coreSum_groups_with_direct site p (fun _ => 0) m ht hl f]
  simp [directAt]

/-- Component weights of one specified bare-skeleton cut, before summing over
any retained edge. The sets in different factors are disjoint terminal fibres. -/
theorem blocks_single_cut (site : D → Option I) (J : Finset I) (S : Finset D)
    (q : L → D) (m : D → ℕ) (hm : ∀ d, (univ.filter fun l => q l = d).card = m d + 1)
    (f : ℕ → ℕ → R) :
    blocks (Forest site J S) (fun l => Sum.inr (q l)) f = ∏ w : Group J,
      let Q := localSet (termSite site J) S w
      f (base J w + Q.card) (∑ d ∈ Q, (m d.val + 1)) *
        ∏ d ∈ Qᶜ, f 1 (m d.val + 1) := by
  let p : L → Option I ⊕ D := fun l => .inr (q l)
  have ht (a : Option I) : countWhere (fun l => p l = .inl a) = 0 := by simp [countWhere,p]
  have hl (d : D) : countWhere (fun l => p l = .inr d) = m d + 1 := by
    exact (count_congr (fun _ => Sum.inr.inj_iff)).trans ((count_filter _).trans (hm d))
  simpa only [directAt,ite_self,sum_const_zero,zero_add] using
    blocks_direct_groups site J S p (fun _ => 0) m ht hl f

end
end DiameterSix.Cuts
