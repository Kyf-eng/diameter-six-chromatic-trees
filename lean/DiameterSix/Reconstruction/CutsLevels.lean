import DiameterSix.Reconstruction.CutsLeafy
import DiameterSix.Reconstruction.SignatureLeafy
import DiameterSix.Reconstruction.StarTransport
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Read the common top-degree normalization from the actual unrooted
joint type table. The inverse of the geometric core isomorphism transports
the original leaf parent, including every direct centre or wing leaf. -/
namespace DiameterSix.Cuts
open Classical Finset SimpleGraph Graph Assembly LevelsSteiner LevelsMarkings
open StarBlocks CoreStarCuts CoreTypesGraph Geometry LeafySource BareComparison
noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
variable (s : Levels A B C) (hd : s.graph.diam = 6)

def hubLeaves (o : Site s) := countAt s hd (.inl o)
def terminalDigit (c : Cluster s) := Fintype.card (Leaf s c) - 1
abbrev BareRoot := {i : Wing s // i ∉ positiveWings (hubLeaves s hd)}

private def digit (n : ℕ) : Multiset ℕ := if n = 0 then 0 else {n-1}

/-- Every positive vertex contributes exactly one encoded star order. -/
def digitsOfRows (rows : Multiset (ℕ × ℕ)) : Multiset ℕ :=
  (rows.map (fun r => digit (r.2-1))).sum

def observedDigits := digitsOfRows (jointTypes s.graph (levels_is_tree s) (card_gt_two s hd))

private theorem sum_singletons {K : Type*} (S : Finset K) (m : K → ℕ) :
    ∑ i ∈ S, ({m i} : Multiset ℕ) = S.val.map m := by
  simpa only [Finset.sum,Multiset.map_map,Function.comp_def] using Multiset.sum_map_singleton (S.val.map m)

private theorem count_digit (c : Cluster s) :
    countAt s hd (.inr c) = terminalDigit s c + 1 := by
  have hp := cluster_count_pos s hd c
  have eq : countAt s hd (.inr c) = Fintype.card (Leaf s c) := by
    rw [countAt_eq_original,cluster_leafCount]
  unfold terminalDigit
  omega

private theorem digits_eq :
    observedDigits s hd =
      univ.val.map (terminalDigit s) +
      (positiveWings (hubLeaves s hd)).val.map (fun i => hubLeaves s hd (some i) - 1) +
      digit (hubLeaves s hd none) := by
  let vDigit := fun v : CoreVertices s.graph => digit (CoreTypesGraph.leafCount (levelParent s hd) v)
  have rows : observedDigits s hd = ∑ v, vDigit v := by
    simp only [observedDigits,digitsOfRows,jointTypes,degreeLeaves,Multiset.map_map,
      Finset.sum,vDigit,levelParent,Function.comp_def,Nat.add_sub_cancel]
  rw [rows, ← (coreEquiv s hd).sum_comp vDigit, Fintype.sum_sum_type, Fintype.sum_option]
  have marked_root (o : Site s) : vDigit (coreEquiv s hd (.inl o)) = digit (hubLeaves s hd o) :=
    congrArg digit (countAt_eq_original s hd (.inl o)).symm
  have terminal (c : Cluster s) : vDigit (coreEquiv s hd (.inr c)) = {terminalDigit s c} := by
    change digit (CoreTypesGraph.leafCount _ _) = _
    rw [←countAt_eq_original,count_digit]
    simp [digit]
  rw [← sum_singletons, ← sum_singletons]
  simp_rw [terminal,marked_root]
  have arms : (∑ i, digit (hubLeaves s hd (some i))) =
      ∑ i ∈ positiveWings (hubLeaves s hd), ({hubLeaves s hd (some i)-1} : Multiset ℕ) := by
    unfold positiveWings
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : hubLeaves s hd (some i) = 0 <;> simp [digit,hi,Nat.pos_of_ne_zero]
  rw [arms]
  rw [add_comm (digit (hubLeaves s hd none) + _), add_comm (digit (hubLeaves s hd none)), ← add_assoc]

private theorem factor_eq :
    ((observedDigits s hd).map slot).prod =
      ((∏ c, slot (terminalDigit s c)) * positiveProduct (hubLeaves s hd)) *
      (if hubLeaves s hd none = 0 then 1 else slot (hubLeaves s hd none-1)) := by
  rw [digits_eq]
  simp only [Multiset.map_add,Multiset.prod_add,positiveProduct,Finset.prod,
    Multiset.map_map,Function.comp_def]
  congr 1
  by_cases hc : hubLeaves s hd none = 0 <;> simp [digit,hc]

private theorem degree_eq :
    (observedDigits s hd).card + (if hubLeaves s hd none = 0 then 1 else 0) =
      Fintype.card (Cluster s) + (positiveWings (hubLeaves s hd)).card + 1 := by
  rw [digits_eq]
  by_cases hc : hubLeaves s hd none = 0 <;>
    simp [digit,hc,Multiset.card_add,← Finset.card_def]

private def actualCoreTreeIso :
    attachLeaves (core (site s)) (parentInCore s hd) ≃g s.graph :=
  (liftIso (coreIso s hd) (levelParent s hd)).trans
    (pruningIso s.graph (levels_is_tree s).isConnected (card_gt_two s hd))

private theorem hub_fibre (o : Site s) :
    (univ.filter (fun l => parentInCore s hd l = .inl o)).card = hubLeaves s hd o := by
  unfold hubLeaves countAt ThreeSpin.leafCount
  apply congrArg Finset.card
  ext
  simp

private theorem terminal_fibre (c : Cluster s) :
    (univ.filter (fun l => parentInCore s hd l = .inr c)).card = terminalDigit s c+1 := by
  rw [← count_digit s hd c]
  unfold countAt ThreeSpin.leafCount
  apply congrArg Finset.card
  ext
  simp

local instance (priority := 11000) (s : Levels A B C) : DecidableEq (Wing s) := Classical.decEq _

private theorem siteFamily_eq (i : Wing s) : siteFamily (site s) (terminalDigit s) i = sitePool s i := by
  unfold siteFamily sitePool
  apply Multiset.map_congr
  · apply congrArg Finset.val
    ext
    simp
  · exact fun _ _ => rfl

/-- With a bare centre, the unrooted joint table supplies both the degree
and the normalization of the classified polynomial on just the bare wings. -/
theorem pruned_mixed_bare {V : Type*} [Fintype V] (G : SimpleGraph V) (g : G.IsTree)
    (ng : 2 < Fintype.card V) (eg : s.graph ≃g G) (hc : hubLeaves s hd none = 0)
    {k : ℕ} (e : Fin k ≃ BareRoot s hd) :
    (coreSum (prunedGraph G) (originalParent G g.isConnected ng) (starBlock gradedSlot)).coeff
        ((observedDigits s hd).card+1) =
      ((observedDigits s hd).map slot).prod * classifiedTop (fun i => sitePool s (e i).val) := by
  let P := parentInCore s hd
  let h := hubLeaves s hd
  let m := terminalDigit s
  have ht := mixed_bare_top (site s) P h m hc (fun o => by
    refine Eq.trans (congrArg Finset.card ?_) (hub_fibre s hd o); ext l; simp [P])
    (fun c => by refine Eq.trans (congrArg Finset.card ?_) (terminal_fibre s hd c); ext l; simp [P]) e
  have hn := degree_eq s hd
  simp only [hc,if_true] at hn
  have fac := factor_eq s hd
  simp only [if_pos hc,mul_one] at fac
  have fam : (fun x => siteFamily (site s) m (e x).val) = (fun x => sitePool s (e x).val) := by
    funext i
    exact siteFamily_eq s (e i).val
  rw [fam] at ht
  rw [pruned_eq_model G g ng (core (site s)) P ((actualCoreTreeIso s hd).trans eg),hn,
    fac]
  exact ht

/-- The corresponding joint-table normalization when the centre has a
direct original leaf. -/
theorem pruned_mixed_leafy {V : Type*} [Fintype V] (G : SimpleGraph V) (g : G.IsTree)
    (ng : 2 < Fintype.card V) (eg : s.graph ≃g G) {a : ℕ} (hc : hubLeaves s hd none = a+1)
    {k : ℕ} (e : Fin k ≃ BareRoot s hd) :
    (coreSum (prunedGraph G) (originalParent G g.isConnected ng) (starBlock gradedSlot)).coeff
        (observedDigits s hd).card =
      ((observedDigits s hd).map slot).prod * symbolicLeafyLayer a (fun i => sitePool s (e i).val) := by
  let P := parentInCore s hd
  let h := hubLeaves s hd
  let m := terminalDigit s
  have ht := mixed_leafy_top (site s) P h m hc (fun o => by
    refine Eq.trans (congrArg Finset.card ?_) (hub_fibre s hd o); ext l; simp [P])
    (fun c => by refine Eq.trans (congrArg Finset.card ?_) (terminal_fibre s hd c); ext l; simp [P]) e
  have hn := degree_eq s hd
  simp only [hc,Nat.succ_ne_zero,if_false,Nat.add_zero] at hn
  have fac := factor_eq s hd
  simp only [hc,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at fac
  have fam : (fun x => siteFamily (site s) m (e x).val) = (fun x => sitePool s (e x).val) := by
    funext i
    exact siteFamily_eq s (e i).val
  rw [fam] at ht
  rw [pruned_eq_model G g ng (core (site s)) P ((actualCoreTreeIso s hd).trans eg),hn,
    fac]
  exact ht

end
end DiameterSix.Cuts
