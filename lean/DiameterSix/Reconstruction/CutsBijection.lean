import DiameterSix.Reconstruction.CutsClassification

/-! The actual retained edge subsets contributing in top degree correspond
bijectively to a nonempty set of absorbed wings and an optional terminal
occurrence in each outside wing. -/
namespace DiameterSix.Cuts
open Classical Finset Polynomial StarBlocks CoreStarCuts SimpleGraph
open scoped Polynomial BigOperators
noncomputable section

private def smallSet (K : Type*) : Option K ≃ {Q : Finset K // Q.card ≤ 1} := by
  let f (o : Option K) : {Q : Finset K // Q.card ≤ 1} := ⟨o.toFinset,by cases o <;> simp⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have v := congrArg Subtype.val h
    cases a <;> cases b <;> simp_all [f]
    exact (singleton_ne_empty _) h.symm
  · rintro ⟨Q,hQ⟩
    rcases (show Q.card = 0 ∨ Q.card = 1 by omega) with h | h
    · obtain rfl := card_eq_zero.mp h
      exact ⟨none,rfl⟩
    · obtain ⟨d,rfl⟩ := card_eq_one.mp h
      exact ⟨some d,rfl⟩

variable {I D L : Type*} [Fintype I] [Fintype D] [Fintype L]

private abbrev Choices (site : D → Option I) (J : Finset I) :=
  (i : {i : I // i ∉ J}) → Option {d : D // site d = some i.val}

private abbrev GoodTerminals (site : D → Option I) (J : Finset I) (S : Finset D) :=
  localSet (termSite site J) S none = ∅ ∧
    ∀ i : {i : I // i ∉ J}, (localSet (termSite site J) S (some i)).card ≤ 1

private def outsideChoices (site : D → Option I) (J : Finset I) :
    {S : Finset D // GoodTerminals site J S} ≃ Choices site J := by
  let coords := sections (termSite site J)
  let P := fun r : (w : Group J) → Finset (Fibre site J w) =>
    r none = ∅ ∧ ∀ i, (r (some i)).card ≤ 1
  let e := coords.subtypeEquiv (p := GoodTerminals site J) (q := P) (fun _ => Iff.rfl)
  let wing (i : {i : I // i ∉ J}) : Option {d : D // site d = some i.val} ≃
      {Q : Finset (Fibre site J (some i)) // Q.card ≤ 1} :=
    (Equiv.optionCongr (Equiv.subtypeEquivRight (fun d => (group_some_iff J i (site d)).symm))).trans (smallSet _)
  let make (z : Choices site J) : (w : Group J) → Finset (Fibre site J w)
    | none => ∅
    | some i => (wing i (z i)).val
  let get (r : Subtype P) (i : {i : I // i ∉ J}) := (wing i).symm ⟨r.val (some i),r.property.2 i⟩
  refine e.trans ⟨get,fun z => ⟨make z,rfl,fun i => (wing i (z i)).property⟩,?_,?_⟩
  · intro r
    apply Subtype.ext
    funext w
    cases w with
    | none => exact r.property.1.symm
    | some i => exact congrArg Subtype.val ((wing i).apply_symm_apply _)
  · intro z
    funext i
    exact (wing i).symm_apply_apply _

/-- Explicit bijection from each attaining actual edge subset to its
nonempty central wing set and its per-wing choice of zero or one actual
terminal. Equal cluster orders correspond to distinct terminal occurrences. -/
def topCutEquiv (site : D → Option I) (q : L → D) (m : D → ℕ)
    (hm : ∀ d, (univ.filter fun l => q l = d).card = m d + 1) :
    {E : {e : Finset (Sym2 (Option I ⊕ D)) // e ⊆ (core site).edgeFinset} //
      (blocks (fromEdgeSet (E.val : Set (Sym2 (Option I ⊕ D))))
        (fun l => Sum.inr (q l)) (starBlock gradedSlot)).coeff (Fintype.card D+1) ≠ 0} ≃
    (Σ J : {J : Finset I // J.Nonempty},
      (i : {i : I // i ∉ J.val}) → Option {d : D // site d = some i.val}) := by
  let P (z : Finset I × Finset D) := z.1.Nonempty ∧ GoodTerminals site z.1 z.2
  let e := (retainedEquiv site).subtypeEquiv (p := P)
    (q := fun E => (blocks (fromEdgeSet (E.val : Set (Sym2 (Option I ⊕ D))))
      (fun l => Sum.inr (q l)) (starBlock gradedSlot)).coeff (Fintype.card D+1) ≠ 0)
    (fun z => (cut_reaches_top_iff site z.1 z.2 q m hm).symm)
  let pieces : Subtype P ≃ Σ J : {J : Finset I // J.Nonempty}, {S : Finset D // GoodTerminals site J.val S} :=
    ⟨fun z => ⟨⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩⟩,
      fun z => ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact e.symm.trans (pieces.trans (Equiv.sigmaCongrRight (fun J => outsideChoices site J.val)))

end
end DiameterSix.Cuts
