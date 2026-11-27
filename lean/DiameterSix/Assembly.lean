import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.Filter
import Mathlib.Logic.Equiv.Basic

/-! Assembly of a finite tree with three levels below the centre. Each level can
be independently labelled. Fibre matching keeps repeated wings, repeated clusters
in one wing, and the terminal leaves in each occurrence separate. -/

noncomputable section

namespace DiameterSix.Assembly

structure Levels (A B C : Type*) where
  parent₂ : B → A
  parent₃ : C → B

abbrev Vertices (A B C : Type*) := Unit ⊕ (A ⊕ (B ⊕ C))

variable {A B C A' B' C' : Type*}

def Levels.parent (s : Levels A B C) : Vertices A B C → Option (Vertices A B C)
  | .inl _ => none
  | .inr (.inl _) => some (.inl ())
  | .inr (.inr (.inl b)) => some (.inr (.inl (s.parent₂ b)))
  | .inr (.inr (.inr c)) => some (.inr (.inr (.inl (s.parent₃ c))))

/-- Only the underlying undirected edges enter this graph. -/
def Levels.graph (s : Levels A B C) : SimpleGraph (Vertices A B C) where
  Adj u v := s.parent u = some v ∨ s.parent v = some u
  symm _ _ h := h.symm
  loopless := by
    rintro (_ | (_ | (_ | _))) <;> simp [Levels.parent]

/-- Compatible bijections on the three levels give a mathlib graph isomorphism. -/
def Levels.isoOfBijections (s : Levels A B C) (t : Levels A' B' C')
    (e₁ : A ≃ A') (e₂ : B ≃ B') (e₃ : C ≃ C')
    (h₂ : ∀ b, t.parent₂ (e₂ b) = e₁ (s.parent₂ b))
    (h₃ : ∀ c, t.parent₃ (e₃ c) = e₂ (s.parent₃ c)) : s.graph ≃g t.graph := by
  let e : Vertices A B C ≃ Vertices A' B' C' :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr e₁ (Equiv.sumCongr e₂ e₃))
  have hp (u) : t.parent (e u) = (s.parent u).map e := by
    rcases u with u | (a | (b | c))
    · rfl
    · rfl
    · simpa only [Levels.parent, e, Equiv.sumCongr_apply, Sum.map_inr,
        Sum.map_inl, Option.map_some] using congrArg
          (fun v : A' => some (Sum.inr (Sum.inl v) : Vertices A' B' C')) (h₂ b)
    · simpa only [Levels.parent, e, Equiv.sumCongr_apply, Sum.map_inr,
        Sum.map_inl, Option.map_some] using congrArg
          (fun v : B' => some (Sum.inr (Sum.inr (Sum.inl v)) : Vertices A' B' C')) (h₃ c)
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro u v
  change (t.parent (e u) = some (e v) ∨ t.parent (e v) = some (e u)) ↔ _
  rw [hp, hp]
  change ((s.parent u).map e = (some v).map e ∨ (s.parent v).map e = (some u).map e) ↔ _
  simp only [(Option.map_injective e.injective).eq_iff]
  rfl

private def bag {I D : Type*} [Fintype I] (f : I → D) : Multiset D :=
  (Finset.univ : Finset I).val.map f

/-- A multiset equality supplies a multiplicity-preserving bijection of its occurrences. -/
private theorem matchBag {I J D : Type*} [Fintype I] [Fintype J]
    (f : I → D) (g : J → D) (h : bag f = bag g) :
    ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  classical
  have hc (d : D) : Fintype.card {i // f i = d} = Fintype.card {j // g j = d} := by
    have hd := congrArg (Multiset.count d) h
    simpa only [bag, Multiset.count_map, Fintype.card_subtype, Finset.card_def,
      Finset.filter_val, eq_comm] using hd
  let e (d : D) := Fintype.equivOfCardEq (hc d)
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

private def glue {I J D E : Type*} {f : I → D} {g : J → E} (e : D ≃ E)
    (q : ∀ d, {i // f i = d} ≃ {j // g j = e d}) : I ≃ J :=
  (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongr e q).trans (Equiv.sigmaFiberEquiv g))

private theorem glue_parent {I J D E : Type*} {f : I → D} {g : J → E} (e : D ≃ E)
    (q : ∀ d, {i // f i = d} ≃ {j // g j = e d}) (i : I) :
    g (glue e q i) = e (f i) := (q (f i) ⟨i, rfl⟩).property

variable [Fintype A] [Fintype B] [Fintype C] [Fintype A'] [Fintype B'] [Fintype C']

/-- For a level-two vertex, count its original leaves at level three. -/
def Levels.terminalCount (s : Levels A B C) (b : B) : ℕ := by
  classical exact Fintype.card {c // s.parent₃ c = b}

/-- For each level-one branch, record the multiset of its children's leaf counts. -/
def Levels.branch (s : Levels A B C) (a : A) : Multiset ℕ := by
  classical exact bag (fun b : {b // s.parent₂ b = a} => s.terminalCount b.val)

def Levels.signature (s : Levels A B C) : Multiset (Multiset ℕ) := bag s.branch

/-- Repeated terminal counts lead to bijections of occurrences inside each fixed
branch. The bijections of the final leaf fibres are then glued over those occurrences. -/
def Levels.isoOfSignature (s : Levels A B C) (t : Levels A' B' C')
    (h : s.signature = t.signature) : s.graph ≃g t.graph := by
  classical
  let m₁ := matchBag s.branch t.branch h
  let e₁ := m₁.choose
  have he₁ (a : A) : s.branch a = t.branch (e₁ a) := m₁.choose_spec a
  have m₂ (a : A) := matchBag
    (fun b : {b // s.parent₂ b = a} => s.terminalCount b.val)
    (fun b : {b // t.parent₂ b = e₁ a} => t.terminalCount b.val) (he₁ a)
  let q₂ := fun a => (m₂ a).choose
  let e₂ := glue e₁ q₂
  have he₂ (b : B) : s.terminalCount b = t.terminalCount (e₂ b) :=
    (m₂ (s.parent₂ b)).choose_spec ⟨b, rfl⟩
  let q₃ (b : B) : {c // s.parent₃ c = b} ≃ {c // t.parent₃ c = e₂ b} :=
    Fintype.equivOfCardEq (he₂ b)
  exact s.isoOfBijections t e₁ e₂ (glue e₂ q₃) (glue_parent e₁ q₂) (glue_parent e₂ q₃)

structure WingParameters where
  directLeaves : ℕ
  /-- Each entry is the cluster order minus two. -/
  clusters : Multiset ℕ

structure Parameters where
  directLeaves : ℕ
  /-- Each entry is the cluster order minus two. -/
  clusters : Multiset ℕ
  wings : Multiset WingParameters

/-- A shallow centre cluster contributes q−1 zeroes. A deep wing contributes one
zero per direct leaf, and a positive entry q−1 for every cluster of order q. -/
def Parameters.signature (p : Parameters) : Multiset (Multiset ℕ) :=
  Multiset.replicate p.directLeaves 0 +
  p.clusters.map (fun j => Multiset.replicate (j+1) 0) +
  p.wings.map (fun w => Multiset.replicate w.directLeaves 0 + w.clusters.map Nat.succ)

/-- Equality of recovered centre and wing parameters constructs an unrooted
isomorphism between independently labelled three-level presentations. -/
def isoOfParameters (s : Levels A B C) (t : Levels A' B' C') (p q : Parameters)
    (hs : s.signature = p.signature) (ht : t.signature = q.signature) (hpq : p = q) :
    s.graph ≃g t.graph :=
  s.isoOfSignature t (hs.trans ((congrArg Parameters.signature hpq).trans ht.symm))

section FromTree

open SimpleGraph

variable {V : Type*}

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem levelsConnected (s : Levels A B C) : s.graph.Connected := by
  let r : Vertices A B C := .inl ()
  have e₁ (a : A) : s.graph.Adj r (.inr (.inl a)) := Or.inr rfl
  have e₂ (b : B) : s.graph.Adj (.inr (.inl (s.parent₂ b))) (.inr (.inr (.inl b))) := Or.inr rfl
  have e₃ (c : C) : s.graph.Adj (.inr (.inr (.inl (s.parent₃ c)))) (.inr (.inr (.inr c))) :=
    Or.inr rfl
  apply (connected_iff_exists_forall_reachable _).2
  refine ⟨r, ?_⟩
  rintro (⟨⟩ | (a | (b | c)))
  · exact Reachable.refl _
  · exact (e₁ a).reachable
  · exact (e₁ _).reachable.trans (e₂ b).reachable
  · exact ((e₁ _).reachable.trans (e₂ _).reachable).trans (e₃ c).reachable

abbrev Shell (G : SimpleGraph V) (r : V) (k : ℕ) := {x : V // G.dist x r = k}

private theorem closer {G : SimpleGraph V} (hG : G.Connected) {r x : V} {k : ℕ}
    (hx : G.dist x r = k+1) : ∃ y, G.Adj x y ∧ G.dist y r = k := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x r
  cases p with
  | nil => rw [Walk.length_nil, hx] at hp; omega
  | @cons _ y _ hxy q =>
    have hy := SimpleGraph.dist_le q
    have htri := hG.dist_triangle (u := x) (v := y) (w := r)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxy, hx] at htri
    rw [Walk.length_cons, hx] at hp
    exact ⟨y, hxy, by omega⟩

/-- At each positive depth a parent can be chosen on a shortest path. -/
def levelsOfTree (G : SimpleGraph V) (hG : G.Connected) (r : V) :
    Levels (Shell G r 1) (Shell G r 2) (Shell G r 3) where
  parent₂ b := ⟨(closer hG (k := 1) b.property).choose, (closer hG b.property).choose_spec.2⟩
  parent₃ c := ⟨(closer hG (k := 2) c.property).choose, (closer hG c.property).choose_spec.2⟩

private def original (G : SimpleGraph V) (r : V) :
    Vertices (Shell G r 1) (Shell G r 2) (Shell G r 3) → V
  | .inl _ => r
  | .inr (.inl a) => a.val
  | .inr (.inr (.inl b)) => b.val
  | .inr (.inr (.inr c)) => c.val

private def shellEquiv (G : SimpleGraph V) (hG : G.Connected) (r : V)
    (hr : ∀ v, G.dist v r ≤ 3) :
    Vertices (Shell G r 1) (Shell G r 2) (Shell G r 3) ≃ V := by
  classical
  let loc (v : V) : Vertices (Shell G r 1) (Shell G r 2) (Shell G r 3) :=
    if h : G.dist v r = 1 then .inr (.inl ⟨v,h⟩)
    else if h : G.dist v r = 2 then .inr (.inr (.inl ⟨v,h⟩))
    else if h : G.dist v r = 3 then .inr (.inr (.inr ⟨v,h⟩))
    else .inl ()
  refine ⟨original G r, loc, ?_, ?_⟩
  · rintro (u | (a | (b | c)))
    · cases u
      have h0 : G.dist r r = 0 := hG.dist_eq_zero_iff.mpr rfl
      change loc r = _
      dsimp only [loc]
      rw [dif_neg (show G.dist r r ≠ 1 by omega), dif_neg (show G.dist r r ≠ 2 by omega),
        dif_neg (show G.dist r r ≠ 3 by omega)]
    · change loc a.val = _
      dsimp only [loc]
      rw [dif_pos a.property]
    · change loc b.val = _
      dsimp only [loc]
      have hb := b.property
      rw [dif_neg (show G.dist b.val r ≠ 1 by omega), dif_pos b.property]
    · change loc c.val = _
      dsimp only [loc]
      have hc := c.property
      rw [dif_neg (show G.dist c.val r ≠ 1 by omega), dif_neg (show G.dist c.val r ≠ 2 by omega),
        dif_pos c.property]
  · intro v
    dsimp only [loc]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    change r = v
    exact (hG.dist_eq_zero_iff.mp (show G.dist v r = 0 by have := hr v; omega)).symm

private theorem parent_edge (G : SimpleGraph V) (hG : G.Connected) (r : V)
    {u v : Vertices (Shell G r 1) (Shell G r 2) (Shell G r 3)}
    (h : (levelsOfTree G hG r).parent u = some v) : G.Adj (original G r u) (original G r v) := by
  rcases u with ⟨⟩ | (a | (b | c))
  · cases h
  · cases h
    exact SimpleGraph.dist_eq_one_iff_adj.mp a.property
  · cases h
    exact (closer hG (k := 1) b.property).choose_spec.1
  · cases h
    exact (closer hG (k := 2) c.property).choose_spec.1

/-- A connected spanning subgraph of a finite tree equals the tree. -/
theorem spanningTree_eq [Fintype V] {G H : SimpleGraph V}
    (hG : G.IsTree) (hH : H.Connected) (hle : H ≤ G) : H = G := by
  classical
  have hsize := hH.card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hsize
  apply SimpleGraph.edgeFinset_inj.mp
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    rcases e with ⟨a,b⟩
    simpa using hle (show H.Adj a b by simpa using he)
  · have h := hG.card_edgeFinset
    omega

/-- Any finite tree with a given vertex at distance at most three from every
vertex is isomorphic to its three shell presentation. The chosen predecessors
exhaust the original edges since they already span a connected subgraph of a tree. -/
def treeLevelIso [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    (hr : ∀ v, G.dist v r ≤ 3) : (levelsOfTree G hG.isConnected r).graph ≃g G := by
  classical
  let s := levelsOfTree G hG.isConnected r
  let e := shellEquiv G hG.isConnected r hr
  let H := s.graph.map e.toEmbedding
  have iso : s.graph ≃g H := SimpleGraph.Iso.map e s.graph
  have hle : H ≤ G := by
    rintro _ _ ⟨u,v,h,rfl,rfl⟩
    rcases h with h | h
    · exact parent_edge G hG.isConnected r h
    · exact (parent_edge G hG.isConnected r h).symm
  have iso' : H ≃g G := by
    rw [spanningTree_eq hG (iso.connected_iff.mp (levelsConnected s)) hle]
  exact iso.trans iso'

private theorem lengthsAt {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (k : ℕ) :
    (p.take k).length = min k p.length ∧ (p.drop k).length = p.length - k := by
  induction p generalizing k with
  | nil => cases k <;> simp [Walk.take, Walk.drop]
  | cons h p ih =>
    cases k with
    | zero => simp [Walk.take, Walk.drop]
    | succ k =>
      simp only [Walk.take, Walk.drop, Walk.length_cons, (ih k).1, (ih k).2]
      omega

private theorem midpointBound {G : SimpleGraph V} (hG : G.IsTree) {a b r : V}
    (p : G.Walk a b) (hp : p.IsPath) (hr : r ∈ p.support) (v : V) :
    G.dist v r + min (G.dist r a) (G.dist r b) ≤ max (G.dist v a) (G.dist v b) := by
  classical
  obtain ⟨pa, ha⟩ := hG.isConnected.exists_walk_length_eq_dist v a
  obtain ⟨pb, hb⟩ := hG.isConnected.exists_walk_length_eq_dist v b
  let walk := pa.reverse.append pb
  have he : p = walk.bypass := congrArg Subtype.val
    (hG.IsAcyclic.path_unique ⟨p, hp⟩ ⟨walk.bypass, walk.bypass_isPath⟩)
  have hm : r ∈ walk.support := walk.support_bypass_subset (he ▸ hr)
  have tr {w : V} (q : G.Walk v w) (hq : r ∈ q.support) :
      G.dist v r + G.dist r w ≤ q.length := by
    have hh := Nat.add_le_add (SimpleGraph.dist_le (q.takeUntil r hq))
      (SimpleGraph.dist_le (q.dropUntil r hq))
    rwa [← Walk.length_append, Walk.take_spec] at hh
  rcases (Walk.mem_support_append_iff _ _).mp hm with h | h
  · have := tr pa (by simpa only [Walk.support_reverse, List.mem_reverse] using h)
    omega
  · have := tr pb h
    omega

/-- A diameter-six tree has a unique vertex from which all distances are at most
three. Every vertex lies on the opposite side of the midpoint from at least one
endpoint of a fixed diametral path, as witnessed by the unique path in a tree. -/
theorem diameterSixCentre {G : SimpleGraph V} (hG : G.IsTree) (hd : G.diam = 6) :
    ∃! r : V, ∀ v, G.dist v r ≤ 3 := by
  letI := hG.isConnected.nonempty
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp,hlen⟩ := hG.isConnected.exists_path_of_dist a b
  let r := p.getVert 3
  have hl : G.dist a r ≤ 3 := by
    have hh := SimpleGraph.dist_le (p.take 3)
    rw [(lengthsAt p 3).1, hlen, hab, hd] at hh
    exact hh
  have hr : G.dist r b ≤ 3 := by
    have hh := SimpleGraph.dist_le (p.drop 3)
    rw [(lengthsAt p 3).2, hlen, hab, hd] at hh
    exact hh
  have htri := hG.isConnected.dist_triangle (u := a) (v := r) (w := b)
  have hl' : G.dist r a = 3 := by rw [SimpleGraph.dist_comm]; omega
  have hr' : G.dist r b = 3 := by omega
  have upper (u v : V) : G.dist u v ≤ 6 := by
    rw [← hd]
    exact G.dist_le_diam (G.ediam_ne_top_of_diam_ne_zero (by omega))
  have bound (v : V) : G.dist v r + 3 ≤ max (G.dist v a) (G.dist v b) := by
    simpa only [hl', hr', min_self] using midpointBound (r := r) hG p hp (p.getVert_mem_support 3) v
  refine ⟨r, fun v => ?_, fun w hw => ?_⟩
  · have h := bound v
    have := upper v a
    have := upper v b
    omega
  · apply hG.isConnected.dist_eq_zero_iff.mp
    have ha : G.dist w a ≤ 3 := by rw [SimpleGraph.dist_comm]; exact hw a
    have hb : G.dist w b ≤ 3 := by rw [SimpleGraph.dist_comm]; exact hw b
    have := bound w
    omega

/-- Ordinary graph isomorphism once the two recovered signatures have been identified
on the actual depth-three shells of their respective centres. -/
def treesIsoOfParameters {W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree) (u : V) (v : W)
    (hu : ∀ x, G.dist x u ≤ 3) (hv : ∀ x, H.dist x v ≤ 3) (p : Parameters)
    (hG : (levelsOfTree G g.isConnected u).signature = p.signature)
    (hH : (levelsOfTree H h.isConnected v).signature = p.signature) : G ≃g H :=
  (treeLevelIso G g u hu).symm.trans
    ((isoOfParameters _ _ p p hG hH rfl).trans (treeLevelIso H h v hv))

end FromTree

end DiameterSix.Assembly
