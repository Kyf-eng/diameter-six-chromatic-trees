import DiameterSix.Assembly
import DiameterSix.ColorSeparation
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! The uniform path case of reconstruction, and hence the smallest diameter-six case. -/

noncomputable section

namespace DiameterSix.Paths

open SimpleGraph
open DiameterSix.Graph

variable {V W : Type*} [Fintype V] [Fintype W]

/-- A tree of diameter n on n+1 vertices is the ordinary path graph. The index
map takes i to the i-th vertex of a diametral path, and tree minimality recovers all edges. -/
theorem path_of_order_diam {G : SimpleGraph V} (hg : G.IsTree) (n : ℕ)
    (hd : G.diam = n) (hn : Fintype.card V = n+1) : Nonempty (pathGraph (n+1) ≃g G) := by
  classical
  letI := hg.isConnected.nonempty
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp,hplen⟩ := hg.isConnected.exists_path_of_dist a b
  have hl : p.length = n := hplen.trans (hab.trans hd)
  let f (i : Fin (n+1)) := p.getVert i.val
  have hfinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact hp.getVert_injOn (show i.val ≤ p.length by have := i.isLt; omega)
      (show j.val ≤ p.length by have := j.isLt; omega) hij
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hfinj, by simpa only [Fintype.card_fin] using hn.symm⟩)
  let H := (pathGraph (n+1)).map e.toEmbedding
  have iso : pathGraph (n+1) ≃g H := SimpleGraph.Iso.map e _
  have hle : H ≤ G := by
    rintro _ _ ⟨i,j,hij,rfl,rfl⟩
    change G.Adj (p.getVert i.val) (p.getVert j.val)
    rcases pathGraph_adj.mp hij with h | h
    · rw [← h]
      exact p.adj_getVert_succ (show i.val < p.length by have := j.isLt; omega)
    · rw [← h]
      exact (p.adj_getVert_succ (show j.val < p.length by have := i.isLt; omega)).symm
  have hH := Assembly.spanningTree_eq hg (iso.connected_iff.mp (pathGraph_connected n)) hle
  exact ⟨iso.trans (show H ≃g G by rw [hH])⟩

/-- Among all finite trees, equality of their ordinary power-sum expansions
determines every target whose diameter is its order minus one. -/
theorem iso_of_csf_eq_of_path {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (hg : G.IsTree) (hh : H.IsTree)
    (hpath : Fintype.card V = G.diam+1) (hx : csfInPowerSums G = csfInPowerSums H) :
    Nonempty (G ≃g H) := by
  have coeffs (p : Multiset ℕ) : signedPowerCoeff G p = signedPowerCoeff H p := by
    simpa only [coeff_csfInPowerSums] using
      congrArg (MvPolynomial.coeff (Multiset.toFinsupp p)) hx
  have hcard := order_eq_of_signedPowerCoeff_eq coeffs
  have hd := diam_eq_of_csfInPowerSums_eq hg hh hx
  obtain ⟨e⟩ := path_of_order_diam hg G.diam rfl hpath
  obtain ⟨e'⟩ := path_of_order_diam hh G.diam hd.symm (hcard.symm.trans hpath)
  exact ⟨e.symm.trans e'⟩

private theorem indexBound {n : ℕ} {i j : Fin (n+1)} (q : (pathGraph (n+1)).Walk i j) :
    j.val ≤ i.val + q.length := by
  induction q with
  | nil => simp
  | cons h q ih =>
    have hh := pathGraph_adj.mp h
    rw [Walk.length_cons]
    omega

/-- The metric criterion in the preceding theorem holds for every copy of an
actual path graph, including the one-vertex path. -/
theorem path_order_diam {G : SimpleGraph V} (hg : G.IsTree) {n : ℕ}
    (e : pathGraph (n+1) ≃g G) : Fintype.card V = G.diam+1 := by
  letI := hg.isConnected.nonempty
  have hn : n+1 = Fintype.card V := by simpa using Fintype.card_congr e.toEquiv
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨q,hq,hql⟩ := hg.isConnected.exists_path_of_dist a b
  have hupper := hq.length_lt
  obtain ⟨p,hpl⟩ := hg.isConnected.exists_walk_length_eq_dist (e 0) (e (Fin.last n))
  have hpath := indexBound (p.map e.symm.toHom)
  have hlower : n ≤ G.dist (e 0) (e (Fin.last n)) := by
    simpa [hpl] using hpath
  have hmax : G.dist (e 0) (e (Fin.last n)) ≤ G.diam :=
    G.dist_le_diam (connected_iff_ediam_ne_top.mp hg.isConnected)
  omega

/-- An end-to-end recognition theorem for a finite path target, with arbitrary
finite comparison tree, stated on ordinary power-sum coordinates. -/
theorem path_reconstruction {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (hg : G.IsTree) (hh : H.IsTree) {n : ℕ}
    (path : pathGraph (n+1) ≃g G) (hx : csfInPowerSums G = csfInPowerSums H) :
    Nonempty (G ≃g H) :=
  iso_of_csf_eq_of_path hg hh (path_order_diam hg path) hx

/-- The smallest possible diameter-six order. The comparison tree has no
diameter, size, rooting, or radius hypothesis. -/
theorem sevenVertexDiameterSix {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (hg : G.IsTree) (hh : H.IsTree)
    (hn : Fintype.card V = 7) (hd : G.diam = 6)
    (hx : csfInPowerSums G = csfInPowerSums H) : Nonempty (G ≃g H) :=
  iso_of_csf_eq_of_path hg hh (by omega) hx

/-- Equality of the ordinary proper-colouring polynomials on every finite alphabet
already gives an unrooted graph isomorphism for a path target. -/
theorem path_of_ordinaryCSF {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (hg : G.IsTree) (hh : H.IsTree) {n : ℕ}
    (path : pathGraph (n+1) ≃g G) (hx : OrdinaryCSFEq G H) : Nonempty (G ≃g H) :=
  path_reconstruction hg hh path (csfInPowerSums_eq_of_ordinaryCSFEq hg hh hx)

theorem sevenVertex_of_ordinaryCSF {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (hg : G.IsTree) (hh : H.IsTree)
    (hn : Fintype.card V = 7) (hd : G.diam = 6) (hx : OrdinaryCSFEq G H) :
    Nonempty (G ≃g H) :=
  sevenVertexDiameterSix hg hh hn hd (csfInPowerSums_eq_of_ordinaryCSFEq hg hh hx)

end DiameterSix.Paths
