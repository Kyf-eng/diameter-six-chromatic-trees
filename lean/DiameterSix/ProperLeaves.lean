import DiameterSix.ProperSpin
import DiameterSix.ProperRecognition

/-! Intrinsic properness of an unrooted tree and properness of the data
computed on its three distance shells. -/

noncomputable section
open Classical Finset DiameterSix.Graph DiameterSix.Assembly
namespace DiameterSix.ProperSpin

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

private abbrev R : Vertices A B C := .inl ()
private abbrev Fst (a : A) : Vertices A B C := .inr (.inl a)
private abbrev Snd (b : B) : Vertices A B C := .inr (.inr (.inl b))
private abbrev Thd (c : C) : Vertices A B C := .inr (.inr (.inr c))

private theorem fibre_zero {X Y : Type*} [Fintype X] (f : X → Y) (y : Y) :
    Fintype.card {x // f x = y} = 0 ↔ ∀ x, f x ≠ y := by
  classical
  constructor
  · intro h x hx
    have hp : 0 < Fintype.card {z // f z = y} := Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
    omega
  · intro h
    exact Fintype.card_eq_zero_iff.mpr ⟨fun x => h x.val x.property⟩

omit [Fintype A] in
private theorem branch_empty (s : Levels A B C) (a : A) :
    s.branch a = 0 ↔ ∀ b, s.parent₂ b ≠ a := by
  classical
  have card : (s.branch a).card = Fintype.card {b // s.parent₂ b = a} := by
    change ((univ : Finset {b // s.parent₂ b = a}).val.map _).card = _
    simp
  rw [←Multiset.card_eq_zero,card,fibre_zero]

omit [Fintype A] in
private theorem in_branch (s : Levels A B C) (a : A) (n : ℕ) :
    n ∈ s.branch a ↔ ∃ b, s.parent₂ b = a ∧ s.terminalCount b = n := by
  change n ∈ (univ : Finset {b // s.parent₂ b = a}).val.map (fun b => s.terminalCount b.val) ↔ _
  constructor
  · intro hn
    obtain ⟨b,_,hb⟩ := Multiset.mem_map.mp hn
    exact ⟨b.val,b.property,hb⟩
  · rintro ⟨b,hb,hn⟩
    exact Multiset.mem_map.mpr ⟨⟨b,hb⟩,by simp,hn⟩

private theorem in_signature (s : Levels A B C) (m : Multiset ℕ) :
    m ∈ s.signature ↔ ∃ a, s.branch a = m := by
  change m ∈ (univ : Finset A).val.map s.branch ↔ _
  simp

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem adj_root (s : Levels A B C) (v : Vertices A B C) :
    s.graph.Adj R v ↔ ∃ a, v=Fst a := by
  rcases v with ⟨⟩ | (a | (b | c)) <;> simp [Levels.graph,Levels.parent]

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem adj_fst (s : Levels A B C) (a : A) (v : Vertices A B C) :
    s.graph.Adj (Fst a) v ↔ v=R ∨ ∃ b, s.parent₂ b=a ∧ v=Snd b := by
  rcases v with ⟨⟩ | (j | (b | c)) <;> simp [Levels.graph,Levels.parent]

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem adj_snd (s : Levels A B C) (b : B) (v : Vertices A B C) :
    s.graph.Adj (Snd b) v ↔ v=Fst (s.parent₂ b) ∨ ∃ c, s.parent₃ c=b ∧ v=Thd c := by
  rcases v with ⟨⟩ | (a | (j | c)) <;> simp [Levels.graph,Levels.parent,eq_comm]

omit [Fintype A] in
private theorem leaf_fst (s : Levels A B C) (a : A) :
    originalLeaf s.graph (Fst a) ↔ s.branch a = 0 := by
  rw [branch_empty]
  constructor
  · rintro ⟨v,_,hu⟩ b hb
    have e := (hu R ((adj_fst s _ _).mpr (Or.inl rfl))).trans
      (hu (Snd b) ((adj_fst s _ _).mpr (Or.inr ⟨b,hb,rfl⟩))).symm
    simp [R,Snd] at e
  · intro h
    refine ⟨R,(adj_fst s _ _).mpr (Or.inl rfl),fun v hv => ?_⟩
    obtain rfl | ⟨b,hb,_⟩ := (adj_fst s _ _).mp hv
    · rfl
    · exact (h b hb).elim

omit [Fintype A] [Fintype B] in
private theorem leaf_snd (s : Levels A B C) (b : B) :
    originalLeaf s.graph (Snd b) ↔ s.terminalCount b = 0 := by
  change _ ↔ Fintype.card {c // s.parent₃ c=b} = 0
  rw [fibre_zero]
  constructor
  · rintro ⟨v,_,hu⟩ c hc
    have e := (hu (Fst (s.parent₂ b)) ((adj_snd s _ _).mpr (Or.inl rfl))).trans
      (hu (Thd c) ((adj_snd s _ _).mpr (Or.inr ⟨c,hc,rfl⟩))).symm
    simp [Fst,Thd] at e
  · intro h
    refine ⟨Fst (s.parent₂ b),(adj_snd s _ _).mpr (Or.inl rfl),fun v hv => ?_⟩
    obtain rfl | ⟨c,hc,_⟩ := (adj_snd s _ _).mp hv
    · rfl
    · exact (h c hc).elim

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem leaf_thd (s : Levels A B C) (c : C) : originalLeaf s.graph (Thd c) := by
  refine ⟨Snd (s.parent₃ c),Or.inl rfl,?_⟩
  rintro (⟨⟩ | (a | (b | j))) ha <;> simp_all [Levels.graph,Levels.parent,eq_comm]

private theorem root_nonleaf (s : Levels A B C) (hs : 2 ≤ Proper.deepCount s.signature) :
    ¬originalLeaf s.graph R := by
  rw [deepCount_eq] at hs
  obtain ⟨a,_,b,_,hab⟩ := Finset.one_lt_card.mp hs
  rintro ⟨v,_,hu⟩
  have e := (hu (Fst a) ((adj_root s _).mpr ⟨a,rfl⟩)).trans
    (hu (Fst b) ((adj_root s _).mpr ⟨b,rfl⟩)).symm
  exact hab (by simpa using e)

/-- A geometric characterization of the exact positivity hypotheses used in
three-color elimination. All vertices and edges in the left side belong to
the original three-level simple graph. -/
theorem shell_allLeafy_iff (s : Levels A B C) (hs : 2 ≤ Proper.deepCount s.signature) :
    (∀ v, ¬originalLeaf s.graph v → ∃ l, s.graph.Adj v l ∧ originalLeaf s.graph l) ↔
    allLeafy (Proper.ofShellSignature s.signature hs) := by
  classical
  rw [show allLeafy (Proper.ofShellSignature s.signature hs) ↔ 0 ∈ s.signature ∧
      ∀ m ∈ s.signature, m.filter (· ≠ 0) ≠ 0 → 0 ∈ m from Proper.leafy_signature_iff _ hs]
  have hr := root_nonleaf s hs
  constructor
  · intro h
    obtain ⟨l,hl,hleaf⟩ := h R hr
    obtain ⟨a,rfl⟩ := (adj_root s l).mp hl
    refine ⟨(in_signature s 0).mpr ⟨a,(leaf_fst s a).mp hleaf⟩,?_⟩
    intro m hm hp
    obtain ⟨w,rfl⟩ := (in_signature s m).mp hm
    have hn : s.branch w ≠ 0 := fun hz => hp (by simp [hz])
    obtain ⟨u,hu,hu'⟩ := h (Fst w) (fun hleaf => hn ((leaf_fst s w).mp hleaf))
    obtain rfl | ⟨b,hb,rfl⟩ := (adj_fst s _ _).mp hu
    · exact (hr hu').elim
    · exact (in_branch s _ _).mpr ⟨b,hb,(leaf_snd s b).mp hu'⟩
  · rintro ⟨h0,hwing⟩ (⟨⟩ | (a | (b | c))) hn
    · obtain ⟨a,ha⟩ := (in_signature s 0).mp h0
      exact ⟨Fst a,(adj_root s _).mpr ⟨a,rfl⟩,(leaf_fst s _).mpr ha⟩
    · have hm : s.branch a ≠ 0 := fun hz => hn ((leaf_fst s _).mpr hz)
      have someZero : 0 ∈ s.branch a := by
        by_cases hpos : (s.branch a).filter (· ≠ 0) ≠ 0
        · exact hwing _ ((in_signature s _).mpr ⟨a,rfl⟩) hpos
        · obtain ⟨j,hj⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hm)
          by_cases hj0 : j=0
          · exact hj0 ▸ hj
          · have hx : j ∈ (s.branch a).filter (· ≠ 0) := Multiset.mem_filter.mpr ⟨hj,hj0⟩
            rw [not_not.mp hpos] at hx
            simp at hx
      obtain ⟨b,hb,hz⟩ := (in_branch s _ _).mp someZero
      exact ⟨Snd b,(adj_fst s _ _).mpr (Or.inr ⟨b,hb,rfl⟩),(leaf_snd s _).mpr hz⟩
    · have hp : 0<s.terminalCount b := Nat.pos_of_ne_zero (fun hz => hn ((leaf_snd s _).mpr hz))
      obtain ⟨⟨c,hc⟩⟩ := Fintype.card_pos_iff.mp hp
      exact ⟨Thd c,(adj_snd s _ _).mpr (Or.inr ⟨c,hc,rfl⟩),leaf_thd s c⟩
    · exact (hn (leaf_thd s c)).elim

section Transport

variable {V : Type*}

/-- In a genuine diameter-six tree the shell weight test is equivalent to
the root-free condition that every nonleaf have a leaf neighbor. -/
theorem tree_allLeafy_iff [Fintype V] (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6) :
    AllLeafy G ↔ allLeafy (treeData G g d) := by
  let s := levelsOfTree G g.isConnected (centre G g d)
  let i := treeLevelIso G g (centre G g d) (centre_bound G g d)
  exact (allLeafy_iff_iso i).symm.trans (shell_allLeafy_iff s (deep_bound G g d))

end Transport

end DiameterSix.ProperSpin
