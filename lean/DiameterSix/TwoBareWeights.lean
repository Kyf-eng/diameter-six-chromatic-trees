import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic

/-! Identifying the centre weight from the normalized top layer with two
bare wings. Two explicit perturbations of the all-ones specialization also
cover consecutive proposed weights, when the middle slots agree. -/

namespace DiameterSix.TwoBareWeights
noncomputable section

def pool (s : Multiset ℕ) (r : ℕ → ℚ) : ℚ := (s.map r).sum

def layer (c : ℕ) (p q : Multiset ℕ) (z : ℚ) (r : ℕ → ℚ) : ℚ :=
  (z+r c)*(z+r (c+1)) + (z+r c)*(pool p r + pool q r) + pool p r * pool q r

private lemma affine (p : Multiset ℕ) (t : ℚ) (r : ℕ → ℚ) :
    pool p (fun i => 1 + t*r i) = (p.card : ℚ) + t*pool p r := by
  induction p using Multiset.induction_on with
  | empty => simp [pool]
  | cons j s ih =>
    simp only [pool, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one] at *
    rw [ih]
    ring

private def perturb (a b k l p q t x : ℚ) : ℚ :=
  (x+t*a)*(x+t*b) + (x+t*a)*(k+l+t*(p+q)) + (k+t*p)*(l+t*q)

private lemma compare_coeffs {a b g h k l p q p' q' : ℚ}
    (H : ∀ t x, perturb a b k l p q t x = perturb g h k l p' q' t x) :
    a+b+p+q = g+h+p'+q' ∧ a*(k+l)+l*p+k*q = g*(k+l)+l*p'+k*q' ∧
    a*b+a*(p+q)+p*q = g*h+g*(p'+q')+p'*q' := by
  have h₁ := H 1 0
  have h₂ := H (-1) 0
  have h₃ := H 1 1
  unfold perturb at h₁ h₂ h₃
  refine ⟨?_,?_,?_⟩
  · linear_combination h₃ - h₁
  · linear_combination (1/2:ℚ)*h₁ - (1/2:ℚ)*h₂
  · linear_combination (1/2:ℚ)*h₁ + (1/2:ℚ)*h₂

private lemma no_larger_weight {c c' : ℕ} (hcc : c < c') (p q p' q' : Multiset ℕ)
    (hp : 0 < p.card) (hk : p.card = p'.card) (hl : q.card = q'.card)
    (same : ∀ z r, layer c p q z r = layer c' p' q' z r) : False := by
  have obs (r : ℕ → ℚ) (t x : ℚ) :
      perturb (r c) (r (c+1)) p.card q.card (pool p r) (pool q r) t x =
      perturb (r c') (r (c'+1)) p.card q.card (pool p' r) (pool q' r) t x := by
    have e := same (x-1) (fun i => 1+t*r i)
    simp only [layer, affine, ← hk, ← hl] at e
    unfold perturb
    linear_combination e
  by_cases counts : p.card = q.card
  · let r : ℕ → ℚ := fun i => if i = c'+1 then 1 else 0
    obtain ⟨e₁,e₂,_⟩ := compare_coeffs (obs r)
    simp only [r, if_neg (show c ≠ c'+1 by omega), if_neg (show c+1 ≠ c'+1 by omega),
      if_neg (show c' ≠ c'+1 by omega), if_pos rfl, ← counts] at e₁ e₂
    have hzero : (p.card : ℚ) = 0 := by linear_combination e₂ - (p.card:ℚ)*e₁
    exact (Nat.ne_of_gt hp) (by exact_mod_cast hzero)
  · let r : ℕ → ℚ := fun i => if i = c then 1 else if i = c'+1 then -1 else 0
    obtain ⟨e₁,e₂,e₃⟩ := compare_coeffs (obs r)
    simp only [r, if_pos rfl, if_neg (show c+1 ≠ c by omega),
      if_neg (show c' ≠ c by omega), if_neg (show c'+1 ≠ c by omega),
      if_neg (show c+1 ≠ c'+1 by omega), if_neg (show c' ≠ c'+1 by omega)] at e₁ e₂ e₃
    change (1+0+pool p r+pool q r) = 0+(-1)+pool p' r+pool q' r at e₁
    change 1*((p.card:ℚ)+q.card)+q.card*pool p r+p.card*pool q r =
      0*((p.card:ℚ)+q.card)+q.card*pool p' r+p.card*pool q' r at e₂
    have hz : ((q.card:ℚ)-p.card)*(pool p' r-pool p r-1) = 0 := by
      linear_combination (p.card:ℚ)*e₁ - e₂
    have neq : (q.card:ℚ)-p.card ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm counts)
    have ep := (mul_eq_zero.mp hz).resolve_left neq
    have ep' : pool p' r = pool p r + 1 := by linarith
    have eq' : pool q' r = pool q r + 1 := by linarith
    change 1*0+1*(pool p r+pool q r)+pool p r*pool q r =
      0*(-1)+0*(pool p' r+pool q' r)+pool p' r*pool q' r at e₃
    rw [ep',eq'] at e₃
    linarith

/-- The order types are supplied with matching arities, which is possible
from the bare vertex type bag. Equal arities are allowed. -/
theorem two_bare_centre_weight {c c' : ℕ} (p q p' q' : Multiset ℕ)
    (hp : 0 < p.card) (hk : p.card = p'.card) (hl : q.card = q'.card)
    (same : ∀ z r, layer c p q z r = layer c' p' q' z r) : c = c' := by
  rcases lt_trichotomy c c' with h | e | h
  · exact (no_larger_weight h p q p' q' hp hk hl same).elim
  · exact e
  · exact (no_larger_weight h p' q' p q (hk ▸ hp) hk.symm hl.symm
      (fun z r => (same z r).symm)).elim

end
end DiameterSix.TwoBareWeights
