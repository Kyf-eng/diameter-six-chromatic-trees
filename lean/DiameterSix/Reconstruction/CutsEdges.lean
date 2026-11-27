import DiameterSix.Reconstruction.CutsModel
import Mathlib.Data.Finset.Option

/-! Index the actual retained edge sets by the surviving trunk and terminal edges.
The labels below are proved to be exactly the connected components of each forest. -/

namespace DiameterSix.Cuts
open Classical Finset SimpleGraph
open scoped BigOperators
noncomputable section

variable {I D : Type*}
private abbrev V (I D : Type*) := Option I ⊕ D

def trunkEdge (D : Type*) (i : I) : Sym2 (V I D) :=
  s(Sum.inl none, Sum.inl (some i))

def terminalEdge (site : D → Option I) (d : D) : Sym2 (V I D) :=
  s(Sum.inl (site d), Sum.inr d)

private theorem trunk_inj : Function.Injective (trunkEdge (I := I) D) := by
  intro a b h
  simpa [trunkEdge, Sym2.eq_iff] using h

private theorem terminal_inj (site : D → Option I) : Function.Injective (terminalEdge site) := by
  intro a b h
  exact (show site a = site b ∧ a = b by simpa [terminalEdge, Sym2.eq_iff] using h).2

private theorem distinct_edges (site : D → Option I) (i : I) (d : D) :
    trunkEdge D i ≠ terminalEdge site d := by
  simp [trunkEdge, terminalEdge, Sym2.eq_iff]

def retained (site : D → Option I) (J : Finset I) (S : Finset D) : Finset (Sym2 (V I D)) :=
  J.image (trunkEdge D) ∪ S.image (terminalEdge site)

private theorem trunk_mem (site : D → Option I) (J : Finset I) (S : Finset D) (i : I) :
    trunkEdge D i ∈ retained site J S ↔ i ∈ J := by
  simp [retained, mem_image, trunk_inj.eq_iff, Ne.symm (distinct_edges site _ _)]

private theorem terminal_mem (site : D → Option I) (J : Finset I) (S : Finset D) (d : D) :
    terminalEdge site d ∈ retained site J S ↔ d ∈ S := by
  simp [retained, mem_image, (terminal_inj site).eq_iff, distinct_edges site]

variable [Fintype I] [Fintype D]

theorem core_edges (site : D → Option I) : (core site).edgeFinset = retained site univ univ := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with (_|_)|_ <;> rcases y with (_|_)|_ <;>
      simp [core, Graph.attachLeaves, trunk, retained, trunkEdge, terminalEdge, mem_image,
        Sym2.eq_iff, mem_edgeFinset, eq_comm]

private theorem retained_subset (site : D → Option I) (J : Finset I) (S : Finset D) :
    retained site J S ⊆ (core site).edgeFinset := by
  rw [core_edges]
  exact union_subset_union (image_subset_image (subset_univ _)) (image_subset_image (subset_univ _))

private theorem recover_retained (site : D → Option I) {E : Finset (Sym2 (V I D))}
    (hE : E ⊆ (core site).edgeFinset) :
    retained site (univ.filter fun i => trunkEdge D i ∈ E)
      (univ.filter fun d => terminalEdge site d ∈ E) = E := by
  apply Subset.antisymm
  · intro e he
    rcases mem_union.mp he with ht | hl
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp hi).2
    · obtain ⟨d, hd, rfl⟩ := mem_image.mp hl
      exact (mem_filter.mp hd).2
  · intro e he
    have hed := hE he
    rw [core_edges] at hed
    rcases mem_union.mp hed with ht | hl
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      exact (trunk_mem ..).2 (mem_filter.mpr ⟨mem_univ _, he⟩)
    · obtain ⟨d, _, rfl⟩ := mem_image.mp hl
      exact (terminal_mem ..).2 (mem_filter.mpr ⟨mem_univ _, he⟩)

/-- Reindex a sum over the powerset of the genuine graph edge set; every actual
terminal is a separate possible edge, independently of its leaf count. -/
def retainedEquiv (site : D → Option I) :
    (Finset I × Finset D) ≃ {E : Finset (Sym2 (Option I ⊕ D)) // E ⊆ (core site).edgeFinset} where
  toFun z := ⟨retained site z.1 z.2,retained_subset ..⟩
  invFun E := (univ.filter (fun i => trunkEdge D i ∈ E.val),univ.filter (fun d => terminalEdge site d ∈ E.val))
  left_inv z := by
    apply Prod.ext
    · ext i
      simp [trunk_mem]
    · ext d
      simp [terminal_mem]
  right_inv E := Subtype.ext (recover_retained site E.property)

/-- Each labelled retained edge set supplies one term of the core sum. -/
theorem sum_retained {R : Type*} [AddCommMonoid R] (site : D → Option I)
    (f : Finset (Sym2 (V I D)) → R) :
    (∑ E ∈ (core site).edgeFinset.powerset, f E) = ∑ J : Finset I, ∑ S : Finset D, f (retained site J S) := by
  classical
  rw [← Fintype.sum_prod_type (f := fun z : Finset I × Finset D => f (retained site z.1 z.2))]
  rw [sum_subtype (p := fun E => E ⊆ (core site).edgeFinset) (core site).edgeFinset.powerset
    (fun _ => mem_powerset) f]
  exact ((retainedEquiv site).sum_comp (fun E => f E.val)).symm

abbrev Forest (site : D → Option I) (J : Finset I) (S : Finset D) :=
  fromEdgeSet (retained site J S : Set (Sym2 (V I D)))

abbrev Labels (J : Finset I) (S : Finset D) := Group J ⊕ {d : D // d ∉ S}

def label (site : D → Option I) (J : Finset I) (S : Finset D) : V I D → Labels J S
  | .inl a => .inl (group J a)
  | .inr d => if h : d ∈ S then .inl (termSite site J d) else .inr ⟨d, h⟩

def representative (J : Finset I) (S : Finset D) : Labels J S → V I D
  | .inl none => .inl none
  | .inl (some i) => .inl (some i.val)
  | .inr d => .inr d.val

omit [Fintype I] [Fintype D] in
private theorem label_repr (site : D → Option I) (J : Finset I) (S : Finset D) :
    ∀ w, label site J S (representative J S w) = w := by
  rintro ((_ | ⟨i,hi⟩) | ⟨d,hd⟩) <;> simp [label, representative, group, *]

omit [Fintype I] [Fintype D] in
private theorem reach_repr (site : D → Option I) (J : Finset I) (S : Finset D) :
    ∀ v, (Forest site J S).Reachable v (representative J S (label site J S v)) := by
  have head (a : Option I) : (Forest site J S).Reachable (.inl a)
      (representative J S (.inl (group J a))) := by
    cases a with
    | none => exact Reachable.refl _
    | some i =>
      by_cases h : i ∈ J
      · simp only [group, h, dif_pos, representative]
        exact (show (Forest site J S).Adj (.inl none) (.inl (some i)) from
          ⟨(trunk_mem site J S i).2 h, by simp⟩).symm.reachable
      · simpa [group, h, representative] using
          (Reachable.refl (G := Forest site J S) (Sum.inl (some i)))
  rintro (a|d)
  · exact head a
  · by_cases h : d ∈ S
    · simp only [label, h, dif_pos]
      exact (show (Forest site J S).Adj (.inl (site d)) (.inr d) from
        ⟨(terminal_mem site J S d).2 h, by simp⟩).symm.reachable.trans (head _)
    · simpa [label, h, representative] using
        (Reachable.refl (G := Forest site J S) (Sum.inr d))

omit [Fintype I] [Fintype D] in
private theorem adj_label (site : D → Option I) (J : Finset I) (S : Finset D) {x y : V I D}
    (h : (Forest site J S).Adj x y) : label site J S x = label site J S y := by
  rcases mem_union.mp h.1 with ht | hl
  · obtain ⟨i,hi,he⟩ := mem_image.mp ht
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [label, group, hi]
  · obtain ⟨d,hd,he⟩ := mem_image.mp hl
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [label, termSite, hd]

omit [Fintype I] [Fintype D] in
/-- The component containing a vertex is determined by its collapsed trunk
label, or by the individual terminal if its own edge was cut. -/
theorem component_iff_label (site : D → Option I) (J : Finset I) (S : Finset D)
    (v : V I D) (w : Labels J S) :
    (Forest site J S).connectedComponentMk v =
        (Forest site J S).connectedComponentMk (representative J S w) ↔ label site J S v = w := by
  constructor
  · intro h
    obtain ⟨p⟩ := ConnectedComponent.exact h
    have along {x y} (walk : (Forest site J S).Walk x y) :
        label site J S x = label site J S y := by
      induction walk with
      | nil => rfl
      | cons edge _ ih => exact (adj_label site J S edge).trans ih
    exact (along p).trans (label_repr site J S w)
  · rintro rfl
    exact ConnectedComponent.sound (reach_repr site J S v)

end
end DiameterSix.Cuts
