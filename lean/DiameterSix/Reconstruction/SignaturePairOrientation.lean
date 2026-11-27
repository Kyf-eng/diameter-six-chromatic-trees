import DiameterSix.Reconstruction.SignaturePairShape
import DiameterSix.Reconstruction.SignaturePairComparison

/-! Orient the two adjacent bare vertices using ordinary data. The
unweighted count of the other neighbours gives the degree excess at each
end. The strictly positive deviation from that count is supported at
the geometric centre. -/

namespace DiameterSix.Geometry
open Classical Finset SimpleGraph Graph Assembly LevelsSteiner LevelsMarkings ThreeSpin CoreTypesGraph
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

private def bareRow (r : ℕ × ℕ) : Multiset ℕ := if r.2 = 1 then {r.1} else 0

private theorem bareRow_pair (G : SimpleGraph V) (n : V → ℕ) (a b : V)
    (ab : a ≠ b) (B : bareVertices n = {a,b}) :
    (∑ u, bareRow (rowFn G n u)) = {G.degree a-1} + {G.degree b-1} := by
  obtain ⟨na,nb⟩ := bare_coordinates _ B
  rw [sum_split_pair a b ab]
  have other (u : OutsidePair a b) : bareRow (rowFn G n u.val) = 0 := by
    have h : n u.val ≠ 0 := by
      intro h
      have v : u.val ∈ bareVertices n := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [B] at v
      exact (mem_compl.mp u.property) v
    simp [bareRow,rowFn,h]
  simp only [other,sum_const_zero,add_zero]
  simp [bareRow,rowFn,na,nb]

theorem well_oriented_pair (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
    (gn : 2 < Fintype.card V) (hn : 2 < Fintype.card W) (hx : OrdinaryCSFEq G H)
    (a b : CoreVertices G) (c d : CoreVertices H)
    (sg : PairShape (prunedGraph G) a b) (sh : PairShape (prunedGraph H) c d)
    (BS : bareVertices (ThreeSpin.leafCount (originalParent G g.isConnected gn)) = {a,b})
    (BT : bareVertices (ThreeSpin.leafCount (originalParent H h.isConnected hn)) = {c,d}) :
    (prunedGraph G).degree a - 1 = (prunedGraph H).degree c - 1 := by
  let P := prunedGraph G
  let Q := prunedGraph H
  let n := ThreeSpin.leafCount (originalParent G g.isConnected gn)
  let m := ThreeSpin.leafCount (originalParent H h.isConnected hn)
  let eA := P.degree a-1
  let eB := P.degree b-1
  let eC := Q.degree c-1
  let eD := Q.degree d-1
  change eA=eC
  have types := jointTypes_of_ordinaryCSFEq G H g h gn hn hx
  have bag : ({eA} : Multiset ℕ) + {eB} = {eC}+{eD} :=
    (bareRow_pair P n a b sg.adj.ne (by rw [BS];ext;simp)).symm.trans ((sum_types G g gn bareRow).trans
      ((congrArg (fun M : Multiset (ℕ × ℕ) => (M.map bareRow).sum) types).trans
      ((sum_types H h hn bareRow).symm.trans (bareRow_pair Q m c d sh.adj.ne (by rw [BT];ext;simp)))))
  by_contra mismatch
  have hA : eA=eD := by
    have inB : eA ∈ ({eC} : Multiset ℕ)+{eD} := bag ▸ (by simp)
    simpa [mismatch] using inB
  have hB : eB=eC := by
    have hsum := congrArg Multiset.sum bag
    simp at hsum
    omega
  have eq := pairResponse_eq G H g h gn hn hx a b d c sg.adj sh.adj.symm BS
    (BT.trans (Finset.pair_comm _ _)) sg.positive sh.positive
    (pair_disjoint P sg a b) (pair_disjoint Q sh d c).symm hA hB
  obtain ⟨na,nb⟩ := bare_coordinates n (a:=a) (b:=b) (by rw [BS];ext;simp)
  obtain ⟨mc,md⟩ := bare_coordinates m (a:=c) (b:=d) (by rw [BT];ext;simp)
  have ra : rowFn P n a = rowFn Q m d := Prod.ext hA (by change n a+1=m d+1;rw [na,md])
  have rb : rowFn P n b = rowFn Q m c := Prod.ext hB (by change n b+1=m c+1;rw [nb,mc])
  have dev : outsideDeviation P a b = outsideDeviation Q d c :=
    sum_other_types G H g h gn hn hx a b d c (fun r => (2:ℚ)^r.1-1)
      sg.adj.ne sh.adj.ne.symm ra rb
  have firstA : (∑ u ∈ pairNeighbours P a b a, jointWeight P n 1 2 u.val) =
      (eA:ℚ)+outsideDeviation P a b := by
    rw [weight_near_pair P a b a sg.adj (.inl rfl),
      all_deviation_near P a b a (fun i => sg.offCentre i.val (outside_ne a b i).1 (outside_ne a b i).2)]
  have firstB : (∑ u ∈ pairNeighbours P a b b, jointWeight P n 1 2 u.val) = (eB:ℚ) := by
    rw [weight_near_pair P a b b sg.adj (.inr rfl),
      zero_deviation_near P a b b (fun i => sg.atWing i.val (outside_ne a b i).1 (outside_ne a b i).2),add_zero]
  have secondD : (∑ u ∈ pairNeighbours Q d c d, jointWeight Q m 1 2 u.val) = (eD:ℚ) := by
    rw [weight_near_pair Q d c d sh.adj.symm (.inl rfl),
      zero_deviation_near Q d c d (fun i => sh.atWing i.val (outside_ne d c i).2 (outside_ne d c i).1),add_zero]
  have secondC : (∑ u ∈ pairNeighbours Q d c c, jointWeight Q m 1 2 u.val) =
      (eC:ℚ)+outsideDeviation Q d c := by
    rw [weight_near_pair Q d c c sh.adj.symm (.inr rfl),
      all_deviation_near Q d c c (fun i => sh.offCentre i.val (outside_ne d c i).2 (outside_ne d c i).1)]
  have value := congrArg (fun f : Polynomial ℚ => f.eval 1) eq
  change (pairResponse P n a b).eval 1 = (pairResponse Q m d c).eval 1 at value
  rw [evalResponse,evalResponse,firstA,firstB,secondD,secondC] at value
  change (2^eA-2^(eA+eB))*((eA:ℚ)+outsideDeviation P a b) + (2^eB-2^(eA+eB))*eB =
    (2^eD-2^(eD+eC))*eD + (2^eC-2^(eD+eC))*((eC:ℚ)+outsideDeviation Q d c) at value
  rw [←hA,←hB,←dev] at value
  have zero : ((2:ℚ)^eA-2^eB)*outsideDeviation P a b = 0 := by linear_combination value
  have powers := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (deviation_pos P sg).ne')
  exact mismatch (((pow_right_injective₀ (by norm_num : (0:ℚ)<2) (by norm_num)) powers).trans hB)

variable {A B C A' B' C' : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype A'] [Fintype B'] [Fintype C']

/-- A bare centre with exactly one bare wing is intrinsically oriented,
including when the two bare vertices have equal excess degree. -/
theorem centreExcess_of_single_bare_wing (s : Levels A B C) (t : Levels A' B' C')
    (hd : s.graph.diam = 6) (he : t.graph.diam = 6) (hx : OrdinaryCSFEq s.graph t.graph)
    (hCs : BareAt s hd none) (hCt : BareAt t he none)
    (hBs : (univ.filter (fun i : Wing s => BareAt s hd (some i))).card = 1)
    (hBt : (univ.filter (fun j : Wing t => BareAt t he (some j))).card = 1) :
    (Cuts.core (site s)).degree (.inl none)-1 = (Cuts.core (site t)).degree (.inl none)-1 := by
  obtain ⟨i,bs⟩ := levelBarePair s hd hCs hBs
  obtain ⟨j,bt⟩ := levelBarePair t he hCt hBt
  rw [←prunedDegree s hd,←prunedDegree t he]
  apply well_oriented_pair s.graph t.graph (levels_is_tree s) (levels_is_tree t)
    (card_gt_two s hd) (card_gt_two t he) hx _ _ _ _ (levelPairShape s hd i) (levelPairShape t he j)
  · rw [bs]
    ext
    simp
  · rw [bt]
    ext
    simp

end
end DiameterSix.Geometry
