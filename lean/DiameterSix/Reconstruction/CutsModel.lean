import DiameterSix.CoreStarCuts

/-! The bare centre, its bare wing roots, and the individual terminal clusters.
After retaining exactly the trunk edges indexed by `J`, every terminal edge
belongs to one of the remaining trunk components. -/

namespace DiameterSix.Cuts
open Classical Finset SimpleGraph
open scoped BigOperators
noncomputable section

def trunk (I : Type*) : SimpleGraph (Option I) where
  Adj a b := a = none ∧ b ≠ none ∨ b = none ∧ a ≠ none
  symm _ _ := Or.symm
  loopless _ := by simp

abbrev core {I D : Type*} (site : D → Option I) :=
  Graph.attachLeaves (trunk I) site

abbrev Group {I : Type*} (J : Finset I) := Option {i : I // i ∉ J}

def group {I : Type*} (J : Finset I) : Option I → Group J
  | none => none
  | some i => if h : i ∈ J then none else some ⟨i, h⟩

def base {I : Type*} (J : Finset I) : Group J → ℕ
  | none => J.card + 1
  | some _ => 1

abbrev termSite {I D : Type*} (site : D → Option I) (J : Finset I) (d : D) :=
  group J (site d)

abbrev Fibre {I D : Type*} (site : D → Option I) (J : Finset I) (w : Group J) :=
  {d : D // termSite site J d = w}

/-- Select the individual terminal edges retained at one trunk component.
The others give singleton core components, each with its own original leaves. -/
def fibreSum {A R : Type*} [Fintype A] [CommRing R] (k : ℕ) (m : A → ℕ)
    (f : ℕ → ℕ → R) : R :=
  ∑ Q : Finset A, f (k + Q.card) (∑ d ∈ Q, (m d + 1)) *
    ∏ d ∈ Qᶜ, f 1 (m d + 1)

end
end DiameterSix.Cuts
