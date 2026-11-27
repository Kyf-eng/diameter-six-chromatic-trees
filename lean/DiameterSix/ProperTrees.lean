import DiameterSix.ProperObservations
import DiameterSix.Assembly

/-! Read the proper-centre parameters directly from the three shells of a
finite tree and transfer polynomial reconstruction to the underlying graph. -/

noncomputable section

namespace DiameterSix.Proper

open DiameterSix.Factorization DiameterSix.Assembly

private inductive BranchKind where
  | leaf
  | shallow (order : ℕ)
  | deep (data : WingData)

private def positive (s : Multiset ℕ) := s.filter (· ≠ 0)

private theorem splitZeros (s : Multiset ℕ) : Multiset.replicate (s.count 0) 0 + positive s = s := by
  induction s using Multiset.induction_on with
  | empty => simp [positive]
  | cons a s ih =>
    by_cases h : a = 0
    · subst a
      simpa [positive, Multiset.count_cons, Multiset.replicate_succ] using congrArg (Multiset.cons 0) ih
    · simpa [positive, Multiset.count_cons, h, Ne.symm h] using congrArg (Multiset.cons a) ih

private def classify (s : Multiset ℕ) : BranchKind :=
  if s = 0 then .leaf else
    if h : positive s = 0 then .shallow (s.count 0 + 1) else
      .deep ⟨s.count 0 + 1, (positive s).map Nat.succ, by
        simpa only [Multiset.card_map] using Multiset.card_pos.mpr h⟩

def wingBranch (w : WingData) : Multiset ℕ :=
  Multiset.replicate (w.weight-1) 0 + w.clusterOrders.map (·-1)

private def BranchKind.decode : BranchKind → Multiset ℕ
  | .leaf => 0
  | .shallow n => Multiset.replicate (n-1) 0
  | .deep w => wingBranch w

private theorem classify_decode (s : Multiset ℕ) : (classify s).decode = s := by
  classical
  by_cases hs : s = 0
  · simp [classify, hs, BranchKind.decode]
  by_cases hp : positive s = 0
  · simpa [classify, hs, hp, BranchKind.decode] using splitZeros s
  · simpa [classify, hs, hp, BranchKind.decode, wingBranch, Multiset.map_map, Function.comp_def]
      using splitZeros s

private def leafContribution : BranchKind → ℕ
  | .leaf => 1
  | _ => 0

private def centerContribution : BranchKind → Multiset ℕ
  | .shallow n => {n}
  | _ => 0

private def wingContribution : BranchKind → Multiset WingData
  | .deep w => {w}
  | _ => 0

/-- The number of level-one vertices having a descendant at level three. -/
def deepCount (s : Multiset (Multiset ℕ)) : ℕ :=
  ((s.map classify).bind wingContribution).card

/-- A branch is deep precisely when its level-two count bag has a positive entry. -/
theorem deepCount_eq_filter (s : Multiset (Multiset ℕ)) :
    deepCount s = (s.filter (fun m => m.filter (· ≠ 0) ≠ 0)).card := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [deepCount]
  | cons a s ih =>
    have hs : ((s.map classify).bind wingContribution).card =
        (s.filter (fun m => m.filter (· ≠ 0) ≠ 0)).card := ih
    rw [deepCount, Multiset.map_cons, Multiset.cons_bind, Multiset.card_add, hs]
    by_cases ha : a = 0
    · subst a
      simp [deepCount,classify,wingContribution,hs]
    by_cases hp : positive a = 0
    · have hp' : a.filter (· ≠ 0) = 0 := hp
      simp [deepCount,classify,ha,hp,hp',wingContribution,hs]
    · have hp' : a.filter (· ≠ 0) ≠ 0 := hp
      simp [deepCount,classify,ha,hp,hp',wingContribution,hs,add_comm]

/-- A zero child count represents a direct leaf of a wing. A positive child
count n represents a cluster of order n+1. An entire branch with no positive
child count is either a centre leaf or a shallow centre cluster. -/
def ofShellSignature (s : Multiset (Multiset ℕ)) (h : 2 ≤ deepCount s) : Data :=
  {centerWeight := ((s.map classify).map leafContribution).sum + 1,
   centerPool := (s.map classify).bind centerContribution,
   wings := (s.map classify).bind wingContribution,
   many := h}

private theorem directCount (s : Multiset (Multiset ℕ)) :
    ((s.map classify).map leafContribution).sum = s.count 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons m s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,ih,Multiset.count_cons]
    by_cases h : m=0
    · simp [h,classify,leafContribution,add_comm]
    by_cases hp : positive m = 0 <;> simp [classify,h,Ne.symm h,hp,leafContribution]

private theorem localWeights (m : Multiset ℕ) :
    (∀ q ∈ centerContribution (classify m), 1 < q) ∧
    ((∀ w ∈ wingContribution (classify m), 1 < w.weight ∧ ∀ q ∈ w.clusterOrders, 1 < q) ↔
      (positive m ≠ 0 → 0 ∈ m)) := by
  by_cases hm : m = 0
  · simp [hm,classify,centerContribution,wingContribution,positive]
  have hz : 1 < m.count 0+1 ↔ 0 ∈ m := by
    rw [←Multiset.count_pos]
    omega
  by_cases hp : positive m = 0
  · have h : 0 ∈ m := by
      by_contra hn
      have hc : m.count 0 = 0 := Multiset.count_eq_zero_of_not_mem hn
      have hh := splitZeros m
      simp [hp,hc] at hh
      exact hm hh.symm
    simp [classify,hm,hp,centerContribution,wingContribution,hz,h]
  · have higher : ∀ q ∈ (positive m).map Nat.succ, 1 < q := by
      intro q hq
      obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hq
      exact Nat.succ_lt_succ (Nat.pos_of_ne_zero (Multiset.mem_filter.mp hr).2)
    simp [classify,hm,hp,centerContribution,wingContribution,hz,higher]
    exact fun _ a ha => Nat.pos_of_ne_zero (Multiset.mem_filter.mp ha).2

private theorem forall_classes {α : Type*} (s : Multiset (Multiset ℕ)) (f : BranchKind → Multiset α)
    (P : α → Prop) : (∀ a ∈ (s.map classify).bind f, P a) ↔
    ∀ m ∈ s, ∀ a ∈ f (classify m), P a := by
  constructor
  · intro h m hm a ha
    exact h a (Multiset.mem_bind.mpr ⟨_,Multiset.mem_map.mpr ⟨m,hm,rfl⟩,ha⟩)
  · intro h a ha
    obtain ⟨w,hw,ha⟩ := Multiset.mem_bind.mp ha
    obtain ⟨m,hm,rfl⟩ := Multiset.mem_map.mp hw
    exact h m hm a ha

/-- The centre needs an empty branch. Each deep branch needs a child with
zero terminal count. The other entries always give cluster orders above one. -/
theorem leafy_signature_iff (s : Multiset (Multiset ℕ)) (h : 2 ≤ deepCount s) :
    (1 < (ofShellSignature s h).centerWeight ∧
      (∀ q ∈ (ofShellSignature s h).centerPool, 1 < q) ∧
      ∀ w ∈ (ofShellSignature s h).wings, 1 < w.weight ∧ ∀ q ∈ w.clusterOrders, 1 < q) ↔
    0 ∈ s ∧ ∀ m ∈ s, m.filter (· ≠ 0) ≠ 0 → 0 ∈ m := by
  simp only [ofShellSignature,directCount,forall_classes]
  have hz : 1 < s.count 0+1 ↔ 0 ∈ s := by rw [←Multiset.count_pos]; omega
  rw [hz]
  constructor
  · rintro ⟨hc,_,hw⟩
    exact ⟨hc,fun m hm => (localWeights m).2.mp (hw m hm)⟩
  · rintro ⟨hc,hw⟩
    exact ⟨hc,fun m _ => (localWeights m).1,fun m hm => (localWeights m).2.mpr (hw m hm)⟩

def Data.shellSignature (p : Data) : Multiset (Multiset ℕ) :=
  Multiset.replicate (p.centerWeight-1) 0 +
    p.centerPool.map (fun n => Multiset.replicate (n-1) 0) +
    p.wings.map wingBranch

private theorem regroup (s : Multiset BranchKind) :
    Multiset.replicate ((s.map leafContribution).sum) 0 +
      (s.bind centerContribution).map (fun n => Multiset.replicate (n-1) 0) +
      (s.bind wingContribution).map wingBranch = s.map BranchKind.decode := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.cons_bind, Multiset.cons_bind,
      Multiset.map_add, Multiset.map_add, Multiset.map_cons, ← ih]
    cases a <;> simp [leafContribution, centerContribution, wingContribution, BranchKind.decode,
      Nat.add_comm 1, Multiset.replicate_succ, Multiset.cons_add, Multiset.add_cons]

theorem shellSignature_ofShellSignature (s : Multiset (Multiset ℕ)) (h : 2 ≤ deepCount s) :
    (ofShellSignature s h).shellSignature = s := by
  simp only [Data.shellSignature, ofShellSignature, Nat.add_sub_cancel]
  rw [regroup]
  simp only [Multiset.map_map, Function.comp_def, classify_decode, Multiset.map_id']

/-- The actual shell signatures agree when their computed independent-set
polynomials agree, even when their branches carry independent labels. -/
theorem shellSignature_eq_of_independentPolynomial {s t : Multiset (Multiset ℕ)}
    (hs : 2 ≤ deepCount s) (ht : 2 ≤ deepCount t)
    (h : (ofShellSignature s hs).independentPolynomial = (ofShellSignature t ht).independentPolynomial) :
    s = t := by
  rw [←shellSignature_ofShellSignature s hs, ←shellSignature_ofShellSignature t ht,
    independentPolynomial_injective h]

/-- Isomorphism of actual trees with every vertex within distance three of the
given roots and at least two deep branches. Both inputs to the polynomial are
computed directly on their own vertex shells. -/
def treeIsoOfIndependentPolynomial {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
    (u : V) (v : W) (hu : ∀ x, G.dist x u ≤ 3) (hv : ∀ x, H.dist x v ≤ 3)
    (hs : 2 ≤ deepCount (levelsOfTree G g.isConnected u).signature)
    (ht : 2 ≤ deepCount (levelsOfTree H h.isConnected v).signature)
    (he : (ofShellSignature _ hs).independentPolynomial = (ofShellSignature _ ht).independentPolynomial) :
    G ≃g H :=
  (treeLevelIso G g u hu).symm.trans
    ((Levels.isoOfSignature _ _ (shellSignature_eq_of_independentPolynomial hs ht he)).trans
      (treeLevelIso H h v hv))

end DiameterSix.Proper
