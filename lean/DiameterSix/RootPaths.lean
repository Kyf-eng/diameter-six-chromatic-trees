import DiameterSix.Steiner

/-!
# Steiner support in an actual finite tree

If the center lies on a path between two marks, the unrooted Steiner edge
set is exactly the union of all root-to-mark paths. We count that union
when the root paths have the separated edges of an extremal marking.
-/

open Classical Finset SimpleGraph
noncomputable section
namespace DiameterSix.RootPaths

variable {V : Type*} {G : SimpleGraph V}

/-- Joining every mark to an arbitrary root always covers the Steiner support. -/
theorem steiner_subset_root_paths (hG : G.IsTree) (A : Finset V) (z : V)
    (p : (a : A) → G.Walk z a.val) (hp : ∀ a, (p a).IsPath) :
    DiameterSix.Graph.steinerEdges hG A ⊆ Finset.univ.biUnion (fun a : A => (p a).edges.toFinset) := by
  classical
  intro e he
  by_contra hout
  let D : Finset (Sym2 V) := {e}
  have hr (a : A) : (G.deleteEdges (↑D)).Reachable z a.val := by
    apply (DiameterSix.Graph.reachable_delete_iff_avoids hG (p a) (hp a) (↑D)).mpr
    intro d hd hD
    have : d = e := by simpa [D] using hD
    subst d
    exact hout (mem_biUnion.mpr ⟨a, mem_univ _, List.mem_toFinset.mpr hd⟩)
  have hkeep : DiameterSix.Graph.together (G.deleteEdges (↑D)) A :=
    fun u hu v hv => (hr ⟨u, hu⟩).symm.trans (hr ⟨v, hv⟩)
  have hd := (DiameterSix.Graph.together_delete_iff hG A D).mp hkeep
  exact (Finset.disjoint_left.mp hd (by simp [D] : e ∈ D)) he

private theorem steiner_card_bound (hG : G.IsTree) (A : Finset V) (z : V)
    (p : (a : A) → G.Walk z a.val) (hp : ∀ a, (p a).IsPath)
    (entries : Finset (Sym2 V)) (rest : A → Finset (Sym2 V))
    (cover : ∀ a, (p a).edges.toFinset ⊆ entries ∪ rest a) :
    (DiameterSix.Graph.steinerEdges hG A).card ≤ entries.card + ∑ a, (rest a).card := by
  classical
  have hsub : (univ.biUnion (fun a : A => (p a).edges.toFinset)) ⊆ entries ∪ univ.biUnion rest := by
    intro e he
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp he
    rcases mem_union.mp (cover a ha) with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ _, h⟩)
  exact (card_le_card (steiner_subset_root_paths hG A z p hp)).trans
    ((card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))

/-- The extremal edge bound uses at most b distinct wing entries and two
remaining edges per mark. Equality forces all b entries and two remaining
edges at every mark, before any additional graph classification. -/
theorem steiner_bound_and_saturation (hG : G.IsTree) {b : ℕ} (A : Finset V) (z : V)
    (p : (a : A) → G.Walk z a.val) (hp : ∀ a, (p a).IsPath)
    (entries : Finset (Sym2 V)) (rest : A → Finset (Sym2 V))
    (cover : ∀ a, (p a).edges.toFinset ⊆ entries ∪ rest a)
    (hen : entries.card ≤ b) (hrest : ∀ a, (rest a).card ≤ 2) :
    (DiameterSix.Graph.steinerEdges hG A).card ≤ 2 * A.card + b ∧
    ((DiameterSix.Graph.steinerEdges hG A).card = 2 * A.card + b →
      entries.card = b ∧ ∀ a, (rest a).card = 2) := by
  classical
  have htotal := steiner_card_bound hG A z p hp entries rest cover
  have htwo : ∑ _a : A, (2 : ℕ) = 2 * A.card := by simp [Nat.mul_comm]
  have hb : (∑ a, (rest a).card) ≤ 2 * A.card :=
    (Finset.sum_le_sum (fun a _ => hrest a)).trans_eq htwo
  constructor
  · omega
  · intro hmax
    refine ⟨by omega, fun a => ?_⟩
    by_contra hne
    have hlt := Finset.sum_lt_sum (s := (univ : Finset A)) (f := fun t => (rest t).card)
      (g := fun _ => 2) (fun i _ => hrest i) ⟨a, mem_univ _, lt_of_le_of_ne (hrest a) hne⟩
    rw [htwo] at hlt
    change (∑ t, (rest t).card) < 2 * A.card at hlt
    omega

private theorem pairwise_disjoint_of_union_size {ι E : Type*} [Fintype ι] [DecidableEq E]
    (f : ι → Finset E) (h : (univ.biUnion f).card = ∑ i, (f i).card) :
    Pairwise (fun i j => Disjoint (f i) (f j)) := by
  classical
  intro i j hij
  let t := (univ : Finset ι).erase i
  have ht : insert i t = univ := insert_erase (mem_univ _)
  have hi : i ∉ t := by simp [t]
  rw [← ht, biUnion_insert, sum_insert hi] at h
  have htcard : (t.biUnion f).card ≤ ∑ x ∈ t, (f x).card := card_biUnion_le
  have hun := card_union_le (f i) (t.biUnion f)
  have hd : Disjoint (f i) (t.biUnion f) := card_union_eq_card_add_card.mp (by omega)
  exact ((Finset.disjoint_biUnion_right _ _ _).mp hd) j (mem_erase.mpr ⟨hij.symm, mem_univ _⟩)

/-- The equality case also rules out two marks sharing a residual edge.
Two leaves of the same cluster would share its parent edge. -/
theorem steiner_saturation_disjoint (hG : G.IsTree) {b : ℕ} (A : Finset V) (z : V)
    (p : (a : A) → G.Walk z a.val) (hp : ∀ a, (p a).IsPath)
    (entries : Finset (Sym2 V)) (rest : A → Finset (Sym2 V))
    (cover : ∀ a, (p a).edges.toFinset ⊆ entries ∪ rest a)
    (hen : entries.card ≤ b) (hrest : ∀ a, (rest a).card ≤ 2)
    (hmax : (DiameterSix.Graph.steinerEdges hG A).card = 2 * A.card + b) :
    Disjoint entries (univ.biUnion rest) ∧ Pairwise (fun i j => Disjoint (rest i) (rest j)) := by
  classical
  obtain ⟨hin, hres⟩ := (steiner_bound_and_saturation hG A z p hp entries rest cover hen hrest).2 hmax
  have hsum : (∑ a, (rest a).card) = 2 * A.card := by simp [hres, Nat.mul_comm]
  have hb : (univ.biUnion rest).card ≤ ∑ a, (rest a).card := card_biUnion_le
  have hun := card_union_le entries (univ.biUnion rest)
  have hall : (DiameterSix.Graph.steinerEdges hG A).card ≤ (entries ∪ univ.biUnion rest).card := by
    apply card_le_card
    intro e he
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp (steiner_subset_root_paths hG A z p hp he)
    rcases mem_union.mp (cover a ha) with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ _, h⟩)
  exact ⟨card_union_eq_card_add_card.mp (by omega), pairwise_disjoint_of_union_size rest (by omega)⟩

/-- Use one genuine center-crossing path to switch from the unrooted minimal
subtree to the union of paths starting at z. -/
theorem steiner_eq_root_paths (hG : G.IsTree) (A : Finset V) (z : V)
    (p : (a : A) → G.Walk z a.val) (hp : ∀ a, (p a).IsPath)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (crossing : G.Walk u v) (hcross : crossing.IsPath) (hz : z ∈ crossing.support) :
    DiameterSix.Graph.steinerEdges hG A = Finset.univ.biUnion (fun a : A => (p a).edges.toFinset) := by
  classical
  ext e
  apply not_iff_not.mp
  let D : Finset (Sym2 V) := {e}
  have hcut : DiameterSix.Graph.together (G.deleteEdges (D : Set (Sym2 V))) A ↔
      e ∉ DiameterSix.Graph.steinerEdges hG A := by
    simpa [D] using DiameterSix.Graph.together_delete_iff hG A D
  rw [← hcut]
  constructor
  · intro hkeep hmem
    obtain ⟨a, _, hea⟩ := mem_biUnion.mp hmem
    have ha := (DiameterSix.Graph.reachable_delete_iff_avoids hG crossing hcross (↑D)).mp
      (hkeep u hu v hv)
    let pref := crossing.takeUntil z hz
    have hpref : (G.deleteEdges (↑D)).Reachable u z :=
      (pref.toDeleteEdges (↑D) (fun d hd => ha d (crossing.edges_takeUntil_subset hz hd))).reachable
    have hra := hpref.symm.trans (hkeep u hu a.val a.property)
    exact ((DiameterSix.Graph.reachable_delete_iff_avoids hG (p a) (hp a) (↑D)).mp hra e
      (List.mem_toFinset.mp hea)) (by simp [D])
  · intro hout
    have hr (a : A) : (G.deleteEdges (↑D)).Reachable z a.val := by
      apply (DiameterSix.Graph.reachable_delete_iff_avoids hG (p a) (hp a) (↑D)).mpr
      intro d hd he
      have : d = e := by simpa [D] using he
      subst d
      exact hout (mem_biUnion.mpr ⟨a, mem_univ _, List.mem_toFinset.mpr hd⟩)
    intro u hu v hv
    exact (hr ⟨u, hu⟩).symm.trans (hr ⟨v, hv⟩)

/-- The optional entry edge of a deep wing. A central cluster has no entry edge. -/
def entry {b : ℕ} (edge : Fin b → Sym2 V) : Option (Fin b) → Finset (Sym2 V)
  | none => ∅
  | some w => {edge w}

/-- A local path certificate for extremal markings yields the exact cardinality
of the actual graph-theoretic Steiner support. The two private edges at a mark
are the cluster-to-leaf edge and the edge from the cluster to its parent. -/
theorem steiner_card_of_mark_paths (hG : G.IsTree) {b : ℕ} (A : Finset V) (z : V)
    (p : (a : A) → G.Walk z a.val) (hp : ∀ a, (p a).IsPath)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (crossing : G.Walk u v) (hcross : crossing.IsPath) (hz : z ∈ crossing.support)
    (wing : A → Option (Fin b)) (hused : ∀ w : Fin b, ∃ a, wing a = some w)
    (edge : Fin b ⊕ (A ⊕ A) → Sym2 V) (hEdge : Function.Injective edge)
    (hpath : ∀ a, (p a).edges.toFinset = insert (edge (.inr (.inl a)))
      (insert (edge (.inr (.inr a))) (entry (fun w => edge (.inl w)) (wing a)))) :
    (DiameterSix.Graph.steinerEdges hG A).card = 2 * A.card + b := by
  classical
  rw [steiner_eq_root_paths hG A z p hp hu hv crossing hcross hz]
  have hall : Finset.univ.biUnion (fun a : A => (p a).edges.toFinset) = univ.image edge := by
    ext e
    constructor
    · intro he
      obtain ⟨a, _, ha⟩ := mem_biUnion.mp he
      rw [hpath a, mem_insert, mem_insert] at ha
      rcases ha with h | h | h
      · exact mem_image.mpr ⟨_, mem_univ _, h.symm⟩
      · exact mem_image.mpr ⟨_, mem_univ _, h.symm⟩
      · cases hw : wing a with
        | none => simp [hw, entry] at h
        | some w =>
          have he' : e = edge (.inl w) := by simpa [hw, entry] using h
          exact mem_image.mpr ⟨_, mem_univ _, he'.symm⟩
    · intro he
      obtain ⟨tag, _, rfl⟩ := mem_image.mp he
      rcases tag with w | (a | a)
      · obtain ⟨a, ha⟩ := hused w
        exact mem_biUnion.mpr ⟨a, mem_univ _, by simp [hpath, ha, entry]⟩
      · exact mem_biUnion.mpr ⟨a, mem_univ _, by simp [hpath]⟩
      · exact mem_biUnion.mpr ⟨a, mem_univ _, by simp [hpath]⟩
  rw [hall, card_image_of_injective _ hEdge]
  simp [two_mul, Nat.add_comm, Nat.add_left_comm]

end DiameterSix.RootPaths
