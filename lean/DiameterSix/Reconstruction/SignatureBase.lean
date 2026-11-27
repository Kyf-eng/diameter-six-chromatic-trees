import DiameterSix.BareComparison

/-! Geometric branch fibres of an arbitrary three-level tree. All cluster
parameters are the number of leaves of that occurrence minus one. -/

namespace DiameterSix
open Classical Finset Assembly LevelsSteiner LevelsMarkings
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- The centre has no direct leaf, and a level-two child on a deep wing is
always a cluster centre. This is expressed entirely in the parent maps. -/
def BareLevels (s : Levels A B C) : Prop :=
  (∀ a : A, ∃ b, s.parent₂ b = a) ∧
  (∀ b : B, s.parent₂ b ∈ deep s → ∃ c, s.parent₃ c = b)

/-- A shallow cluster is a nonempty branch having no level-three descendant. -/
abbrev Shallow (s : Levels A B C) :=
  {a : A // a ∉ deep s ∧ ∃ b, s.parent₂ b = a}

/-- Each level-two child with a nonempty leaf fibre is a separate occurrence. -/
abbrev WingEnd (s : Levels A B C) (a : A) :=
  {b : B // s.parent₂ b = a ∧ ∃ c, s.parent₃ c = b}

def childCount (s : Levels A B C) (a : A) : ℕ :=
  Fintype.card {b : B // s.parent₂ b = a}

def shallowPool (s : Levels A B C) : Multiset ℕ :=
  univ.val.map fun a : Shallow s => childCount s a.val - 1

def wingPool (s : Levels A B C) (a : A) : Multiset ℕ :=
  univ.val.map fun b : WingEnd s a => s.terminalCount b.val - 1

/-- Numbering used by the Steiner coefficient theorem on this presentation. -/
def sitePool (s : Levels A B C) (i : Fin (siteCount s)) : Multiset ℕ :=
  univ.val.map (clusterParameter s (some i))

/-- The polynomial is independent of names of the geometric sites. -/
def levelsClassifiedTop (s : Levels A B C) := StarBlocks.classifiedTop (sitePool s)

end
end DiameterSix
