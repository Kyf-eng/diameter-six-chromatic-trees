import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Tactic

/-! A bound on the number of nonsingleton star factors from a genuine
retained core graph. A component slot contributes at most one such factor.
Its index is at most its total weight after restoring the original leaves.
Equality forces all vertices carrying leaves into separate components. -/

namespace DiameterSix.CoreStarDegree
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V]

def block (H : SimpleGraph V) (c : H.ConnectedComponent) : Finset V := by
  classical exact univ.filter (fun v => H.connectedComponentMk v = c)

def mass (H : SimpleGraph V) (l : V → ℕ) (c : H.ConnectedComponent) : ℕ :=
  ∑ v ∈ block H c, (1+l v)

def marked (l : V → ℕ) : Finset V := univ.filter (fun v => 0 < l v)

private theorem possible {H : SimpleGraph V} (c : H.ConnectedComponent) (l : V → ℕ)
    (hc : 2 ≤ mass H l c) :
    (∃ v ∈ marked l, H.connectedComponentMk v = c) ∨
      (∃ u v, H.Adj u v ∧ l u = 0 ∧ l v = 0 ∧ H.connectedComponentMk u = c) := by
  classical
  by_cases h : ∃ v ∈ marked l, H.connectedComponentMk v = c
  · exact Or.inl h
  right
  have hz (v : V) (hv : H.connectedComponentMk v = c) : l v = 0 := by
    by_contra hn
    exact h ⟨v,by simp [marked, Nat.pos_of_ne_zero hn], hv⟩
  have hm : mass H l c = (block H c).card := by
    calc
      _ = ∑ v ∈ block H c, 1 := by
        apply sum_congr rfl
        intro v hv
        rw [hz v (mem_filter.mp hv).2, add_zero]
      _ = _ := by simp
  rw [hm] at hc
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hc
  have ublock := (mem_filter.mp hu).2
  have vblock := (mem_filter.mp hv).2
  obtain ⟨p⟩ : H.Reachable u v := ConnectedComponent.exact (ublock.trans vblock.symm)
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ e _ =>
    exact ⟨u,w,e,hz u ublock,hz w ((ConnectedComponent.sound e.reachable).symm.trans ublock),ublock⟩

/-- With no bare--bare edge in the ambient core every active component
contains a distinct vertex of positive leaf count. -/
theorem no_bare_edge {T H : SimpleGraph V} (hHT : H ≤ T) (l : V → ℕ)
    (none : ∀ u v, T.Adj u v → l u = 0 → l v ≠ 0) (S : Finset H.ConnectedComponent)
    (hs : ∀ c ∈ S, 2 ≤ mass H l c) :
    S.card ≤ (marked l).card ∧
      (S.card = (marked l).card → Set.InjOn H.connectedComponentMk (marked l : Set V)) := by
  classical
  have hsub : S ⊆ (marked l).image H.connectedComponentMk := by
    intro c hc
    rcases possible c l (hs c hc) with h | ⟨u,v,hv,hu,hv',_⟩
    · exact mem_image.mpr h
    · exact (none u v (hHT hv) hu hv').elim
  have h1 := card_le_card hsub
  have h2 := Finset.card_image_le (s := marked l) (f := H.connectedComponentMk)
  exact ⟨h1.trans h2,fun e => Finset.card_image_iff.mp (by omega)⟩

/-- When all bare--bare edges in the ambient core meet z, at most one
additional active component is possible. At equality it contains z and
no positive-weight vertex; each other active component has exactly one. -/
theorem all_bare_edges_at_centre {T H : SimpleGraph V} (hHT : H ≤ T) (z : V) (l : V → ℕ)
    (meet : ∀ u v, T.Adj u v → l u = 0 → l v = 0 → u = z ∨ v = z)
    (S : Finset H.ConnectedComponent) (hs : ∀ c ∈ S, 2 ≤ mass H l c) :
    S.card ≤ (marked l).card+1 ∧
      (S.card = (marked l).card+1 →
        Set.InjOn H.connectedComponentMk (marked l : Set V) ∧
        (∀ v ∈ marked l, H.connectedComponentMk v ≠ H.connectedComponentMk z) ∧
        ∀ c, c ∈ S ↔ c = H.connectedComponentMk z ∨ ∃ v ∈ marked l, H.connectedComponentMk v = c) := by
  classical
  let P := (marked l).image H.connectedComponentMk
  let Z := H.connectedComponentMk z
  have sub : S ⊆ insert Z P := by
    intro c hc
    rcases possible c l (hs c hc) with h | ⟨u,v,ha,hu,hv,he⟩
    · exact mem_insert_of_mem (mem_image.mpr h)
    · rcases meet u v (hHT ha) hu hv with uz | vz
      · exact mem_insert.mpr (Or.inl (he.symm.trans (congrArg H.connectedComponentMk uz)))
      · exact mem_insert.mpr (Or.inl (he.symm.trans
          ((ConnectedComponent.sound ha.reachable).trans (congrArg H.connectedComponentMk vz))))
  have h1 := card_le_card sub
  have h2 : (insert Z P).card ≤ P.card+1 := card_insert_le _ _
  have h3 : P.card ≤ (marked l).card := Finset.card_image_le
  refine ⟨by omega, fun e => ?_⟩
  have outside : Z ∉ P := by
    intro h
    rw [insert_eq_of_mem h] at h1
    omega
  have heq : S = insert Z P := eq_of_subset_of_card_le sub (by omega)
  refine ⟨Finset.card_image_iff.mp (show P.card = (marked l).card by omega), ?_, ?_⟩
  · intro v hv eq
    exact outside (mem_image.mpr ⟨v,hv,eq⟩)
  · intro c
    rw [heq,mem_insert]
    simp only [Z,P,mem_image]

/-- Retain precisely those edges whose endpoints were assigned to the
same representative. This is a cut of the input graph. -/
def within (T : SimpleGraph V) (f : V → V) : SimpleGraph V where
  Adj u v := T.Adj u v ∧ f u = f v
  symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless _ h := T.loopless _ h.1

omit [Fintype V] in
private theorem same_label {T : SimpleGraph V} {f : V → V} {u v : V}
    (path : (within T f).Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := path
  induction p with
  | nil => rfl
  | cons h _ ih => exact h.2.trans ih

/-- A one-step assignment to adjacent representatives constructs an actual
retained subgraph. All its components have mass at least two provided each
representative has an original leaf or attracts a second core vertex. -/
theorem cut_from_representatives (T : SimpleGraph V) (l : V → ℕ) (A : Finset V)
    (f : V → V) (fixed : ∀ a ∈ A, f a = a) (targets : ∀ u, f u ∈ A)
    (near : ∀ u, f u = u ∨ T.Adj u (f u))
    (heavy : ∀ a ∈ A, 0 < l a ∨ ∃ v, v ≠ a ∧ f v = a) :
    ∃ H : SimpleGraph V, H ≤ T ∧ ∃ S : Finset H.ConnectedComponent,
      S.card = A.card ∧ (∀ c, c ∈ S) ∧ (∀ c ∈ S, 2 ≤ mass H l c) := by
  classical
  let H := within T f
  have hpath (u : V) : H.Reachable u (f u) := by
    rcases near u with eq | edge
    · rw [eq]
    · exact (show H.Adj u (f u) from ⟨edge,(fixed _ (targets u)).symm⟩).reachable
  let S := A.image H.connectedComponentMk
  refine ⟨H,fun _ _ h => h.1,S, Finset.card_image_iff.mpr ?_, ?_, ?_⟩
  · intro a ha b hb eq
    have ee := same_label (ConnectedComponent.exact eq : H.Reachable a b)
    simpa only [fixed a ha, fixed b hb] using ee
  · intro c
    obtain ⟨u,rfl⟩ := c.exists_rep
    exact mem_image.mpr ⟨f u,targets u,(ConnectedComponent.sound (hpath u)).symm⟩
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    let B := block H (H.connectedComponentMk a)
    have ina : a ∈ B := mem_filter.mpr ⟨mem_univ _,rfl⟩
    rcases heavy a ha with leaf | ⟨v,va,fa⟩
    · have lower := Finset.single_le_sum (f := fun v => 1+l v) (s := B) (fun _ _ => Nat.zero_le _) ina
      exact (show 2 ≤ 1+l a by omega).trans lower
    · have inv : v ∈ B := by
        apply mem_filter.mpr
        exact ⟨mem_univ _,(ConnectedComponent.sound (hpath v)).trans (congrArg H.connectedComponentMk fa)⟩
      have hcard : 2 ≤ B.card := Finset.one_lt_card.mpr ⟨v,inv,a,ina,va⟩
      have lower : (∑ _ ∈ B, (1 : ℕ)) ≤ (∑ v ∈ B, (1+l v)) :=
        sum_le_sum (s := B) (fun v _ => Nat.le_add_right 1 (l v))
      exact hcard.trans (by simpa using lower : B.card ≤ (∑ v ∈ B, (1+l v)))

/-- Without a bare--bare edge, every bare vertex with a neighbour has
a possible representative carrying an original leaf. -/
theorem attain_no_bare_edge (T : SimpleGraph V) (l : V → ℕ)
    (neighbour : ∀ u, l u = 0 → ∃ v, T.Adj u v)
    (none : ∀ u v, T.Adj u v → l u = 0 → l v ≠ 0) :
    ∃ H : SimpleGraph V, H ≤ T ∧ ∃ S : Finset H.ConnectedComponent,
      S.card = (marked l).card ∧ (∀ c, c ∈ S) ∧ (∀ c ∈ S, 2 ≤ mass H l c) := by
  classical
  let f := fun u => if h : l u = 0 then (neighbour u h).choose else u
  have hf (u) (hu : u ∈ marked l) : f u = u := by
    have h : 0 < l u := (mem_filter.mp hu).2
    simp [f, Nat.ne_of_gt h]
  apply cut_from_representatives T l (marked l) f hf
  · intro u
    by_cases h : l u = 0
    · have pos := Nat.pos_of_ne_zero (none _ _ (neighbour u h).choose_spec h)
      simp [marked,f,h,pos]
    · simp [marked,f,h, Nat.pos_of_ne_zero h]
  · intro u
    by_cases h : l u = 0
    · exact Or.inr (by simpa [f,h] using (neighbour u h).choose_spec)
    · exact Or.inl (by simp [f,h])
  · exact fun a ha => Or.inl (mem_filter.mp ha).2

/-- Pair the bare centre with one bare neighbour. Every other bare wing
root may choose any one of its nonbare terminals. This cut has p+1
components, each of mass at least two. -/
theorem attain_with_bare_edge (T : SimpleGraph V) (l : V → ℕ) (z v : V)
    (edge : T.Adj v z) (hz : l z = 0) (hv : l v = 0)
    (other : ∀ u, l u = 0 → u ≠ z → u ≠ v → ∃ a, T.Adj u a ∧ 0 < l a) :
    ∃ H : SimpleGraph V, H ≤ T ∧ ∃ S : Finset H.ConnectedComponent,
      S.card = (marked l).card+1 ∧ (∀ c, c ∈ S) ∧ (∀ c ∈ S, 2 ≤ mass H l c) := by
  classical
  let A := insert z (marked l)
  have vn : v ∉ A := by simp [A,marked,hv,edge.ne]
  have take (u : V) : ∃ a, a ∈ A ∧ (u ∈ A → a = u) ∧
      (a = u ∨ T.Adj u a) ∧ (u = v → a = z) := by
    by_cases inA : u ∈ A
    · exact ⟨u,inA,fun _ => rfl,Or.inl rfl,fun eq => (vn (eq ▸ inA)).elim⟩
    have hu : l u = 0 := by
      by_contra h
      exact inA (mem_insert_of_mem (by simp [marked, Nat.pos_of_ne_zero h]))
    have huz : u ≠ z := by intro eq; exact inA (eq ▸ mem_insert_self _ _)
    by_cases uv : u = v
    · exact ⟨z,mem_insert_self _ _,fun h => (inA h).elim,Or.inr (uv ▸ edge),fun _ => rfl⟩
    obtain ⟨a,ha,pos⟩ := other u hu huz uv
    exact ⟨a,mem_insert_of_mem (by simp [marked,pos]),fun h => (inA h).elim,
      Or.inr ha,fun e => (uv e).elim⟩
  choose f lands fixed near special using take
  have heavy (a) (ha : a ∈ A) : 0 < l a ∨ ∃ w, w ≠ a ∧ f w = a := by
    rcases mem_insert.mp ha with az | hp
    · subst a
      exact Or.inr ⟨v,edge.ne,special v rfl⟩
    · exact Or.inl (mem_filter.mp hp).2
  have witness := cut_from_representatives T l A f fixed lands near heavy
  have size : A.card = (marked l).card+1 := card_insert_of_not_mem (by simp [marked,hz])
  simpa only [size] using witness

end
end DiameterSix.CoreStarDegree
