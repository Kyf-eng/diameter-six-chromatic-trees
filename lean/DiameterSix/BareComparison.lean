import DiameterSix.LevelsMarkings

/-! Use the actual unrooted Steiner observation to recover the remaining
wing pools once the classified star layer, total cluster pool, and already
identified nonbare wing pools are available. The number of remaining
wings may be zero. Cluster orders are encoded as q-2 throughout. -/

namespace DiameterSix.BareComparison
open Classical Finset SimpleGraph Assembly LevelsMarkings BareWings
noncomputable section
variable {A B C A' B' C' : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype A'] [Fintype B'] [Fintype C']

def centralPool (s : Levels A B C) : Multiset ℕ :=
  univ.val.map (clusterParameter s none)

def deepPools (s : Levels A B C) : Multiset (Multiset ℕ) :=
  univ.val.map fun i => univ.val.map (clusterParameter s (some i))

private def factors (W : Multiset (Multiset ℕ)) : Polynomial ℚ :=
  (W.map fun h => poolPoly h-1).prod

private theorem factors_ne (W : Multiset (Multiset ℕ)) (hW : ∀ h ∈ W, h ≠ 0) : factors W ≠ 0 := by
  intro h
  obtain ⟨q,hq,eq⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
  apply hW q hq
  apply poolPoly_injective
  simpa only [poolPoly,Multiset.map_zero,Multiset.prod_zero] using sub_eq_zero.mp eq

private theorem pool_add (S T : Multiset ℕ) : poolPoly (S+T) = poolPoly S*poolPoly T := by
  simp [poolPoly]

private theorem pool_sum (W : Multiset (Multiset ℕ)) : poolPoly W.sum = (W.map poolPoly).prod := by
  induction W using Multiset.induction_on with
  | empty => simp [poolPoly]
  | cons h W ih => simp [pool_add,ih]

/-- The extremal polynomial and the number of deep wings are obtained
from ordinary graph colourings inside this result. The input partitions
are identifications of the known wings among the actual geometric pools. -/
theorem recover_remaining_on_levels {b : ℕ} (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (hx : Graph.OrdinaryCSFEq s.graph t.graph)
    (known : Multiset (Multiset ℕ)) (hk : ∀ h ∈ known, h ≠ 0)
    (F G : Fin b → Multiset ℕ)
    (hs : deepPools s = known + univ.val.map F)
    (ht : deepPools t = known + univ.val.map G)
    (total : centralPool s + (deepPools s).sum = centralPool t + (deepPools t).sum)
    (top : StarBlocks.classifiedTop F = StarBlocks.classifiedTop G) :
    univ.val.map F = univ.val.map G ∧ centralPool s = centralPool t := by
  classical
  have extreme := product_eq_of_ordinaryCSFEq s t hd hx
  have xf : poolPoly (centralPool s) * factors (deepPools s) =
      poolPoly (centralPool t) * factors (deepPools t) := by
    simpa [centralPool,deepPools,factors,steinerWingProduct,Finset.prod,
      Multiset.map_map,Function.comp_def] using extreme
  rw [hs,ht,Multiset.sum_add,Multiset.sum_add] at total
  have residual : centralPool s + (univ.val.map F).sum = centralPool t + (univ.val.map G).sum := by
    apply add_left_cancel (a := known.sum)
    simpa only [add_left_comm,add_assoc] using total
  by_cases hb : b = 0
  · subst b
    simpa using residual
  have total' := congrArg poolPoly residual
  rw [pool_add,pool_add,pool_sum,pool_sum] at total'
  apply StarBlocks.recover_bare_from_blocks (Nat.pos_of_ne_zero hb) F G _ _ top
  · simpa [totalWingProduct, Finset.prod, Multiset.map_map,Function.comp_def] using total'
  · apply mul_left_cancel₀ (factors_ne known hk)
    rw [hs,ht] at xf
    simpa only [factors,Multiset.map_add,Multiset.prod_add,Multiset.map_map,Function.comp_def,
      steinerWingProduct,Finset.prod,mul_left_comm,mul_assoc] using xf

end
end DiameterSix.BareComparison
