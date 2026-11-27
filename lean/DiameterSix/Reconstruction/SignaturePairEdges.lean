import DiameterSix.Reconstruction.GeometryMarks

/-! Counts of blue and internal edges after marking a small set of actual
core vertices. The identities here apply to every finite simple graph. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V]

theorem card_as_sum {I : Type*} (S : Finset I) (P : I → Prop) [DecidablePred P] :
    (S.filter P).card = ∑ i ∈ S, if P i then 1 else 0 := by
  rw [←sum_filter]
  simp

omit [Fintype V] in
private theorem endpointSum (S : Finset V) (a b : V) (h : a ≠ b) :
    (∑ v ∈ S, if v ∈ (s(a,b) : Sym2 V) then 1 else 0) =
      (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := by
  have eq (v : V) :
      (if v ∈ (s(a,b) : Sym2 V) then 1 else 0) =
        (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
    by_cases ha : v = a
    · subst v
      simp [h]
    · by_cases hb : v = b
      · subst v
        simp [ha]
      · simp [Sym2.mem_iff,ha,hb]
  simp only [eq,sum_add_distrib,sum_ite_eq',sum_const_zero]

/-- Counting the incidences of the removed vertices gives the complement
edge count, including one correction for each internal removed edge. -/
theorem inner_complement_degree (G : SimpleGraph V) (S : Finset V) :
    innerEdges G Sᶜ + ∑ v ∈ S, G.degree v = G.edgeFinset.card + innerEdges G S := by
  have d (v : V) : G.degree v = ∑ e ∈ G.edgeFinset, if v ∈ e then 1 else 0 := by
    rw [←card_incidenceFinset_eq_degree,incidenceFinset_eq_filter,card_as_sum]
  have deg : (∑ v ∈ S,G.degree v) =
      ∑ e ∈ G.edgeFinset, ∑ v ∈ S, if v ∈ e then 1 else 0 := by
    simp_rw [d]
    rw [sum_comm]
  rw [deg,innerEdges,card_as_sum,innerEdges,card_as_sum,←sum_add_distrib]
  conv_rhs => lhs; rw [card_eq_sum_ones]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [endpointSum S a b (mem_edgeFinset.mp he).ne]
    have ends (Q : Finset V) :
        (∀ v ∈ (s(a,b) : Sym2 V), v ∈ Q) ↔ a ∈ Q ∧ b ∈ Q := by
      simp [Sym2.mem_iff,or_imp,forall_and]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ends,ha,hb]

omit [Fintype V] in
private theorem both_endpoints (Q : Finset V) (a b : V) :
    (∀ v ∈ (s(a,b) : Sym2 V), v ∈ Q) ↔ a ∈ Q ∧ b ∈ Q := by
  simp [Sym2.mem_iff,or_imp,forall_and]

/-- Adding a vertex creates exactly one internal edge for each of its
neighbours already present. -/
theorem inner_insert (G : SimpleGraph V) (S : Finset V) (v : V) (hv : v ∉ S) :
    innerEdges G (insert v S) = innerEdges G S + (S.filter (G.Adj v)).card := by
  let E := G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)
  let N := S.filter (G.Adj v)
  have inj : Function.Injective (fun u : V => s(v,u)) := by
    intro a b h
    exact (Sym2.eq_iff.mp h).elim (·.2) fun ⟨e,f⟩ => f.trans e
  have disj : Disjoint E (N.image fun u => s(v,u)) := by
    apply Finset.disjoint_left.mpr
    rintro e he he'
    obtain ⟨u,_,rfl⟩ := mem_image.mp he'
    exact hv ((mem_filter.mp he).2 v (by simp))
  have edges : G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ insert v S) =
      E ∪ N.image (fun u => s(v,u)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [E,N,mem_union,mem_filter,mem_edgeFinset,mem_image]
      rw [both_endpoints,both_endpoints]
      simp only [mem_insert,Sym2.eq_iff]
      constructor
      · rintro ⟨hab,(ha|ha),(hb|hb)⟩
        · exact (hab.ne (ha.trans hb.symm)).elim
        · subst a
          exact .inr ⟨b,⟨hb,hab⟩,.inl ⟨rfl,rfl⟩⟩
        · subst b
          exact .inr ⟨a,⟨ha,hab.symm⟩,.inr ⟨rfl,rfl⟩⟩
        · exact .inl ⟨hab,ha,hb⟩
      · rintro (⟨hab,ha,hb⟩ | ⟨u,⟨hu,ha⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
        · exact ⟨hab,.inr ha,.inr hb⟩
        · exact ⟨ha,.inl rfl,.inr hu⟩
        · exact ⟨ha.symm,.inr hu,.inl rfl⟩
  change (G.edgeFinset.filter _).card = E.card + N.card
  rw [edges,card_union_of_disjoint disj,card_image_of_injective _ inj]

end
end DiameterSix.Geometry
