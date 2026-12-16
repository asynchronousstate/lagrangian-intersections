import Mathlib

/-!
# Excessive Lagrangian intersection, proposed subgroup clause
Credit: @asynchronousstate
Source: https://mathoverflow.net/questions/279991/excessive-lagrangian-intersection

Proposed split for maintainer feedback only. The full source also asks for
a general characterization. This statement addresses the universal subgroup
claim by a witness on the equator of the round two-sphere, modelling CP¹.
The rank of the equator over F₂ is two (Smith, arXiv:1510.08031, p. 38).
That computation is external to this geometric threshold statement.

Any subgroup of Ham would act by permutations on the sphere. It would
have to agree with the threshold on every transverse autonomous time-one
map considered here. No condition on other permutations is necessary.
-/

namespace OMA.S_mo_279991

open scoped ContDiff

abbrev Space := ℝ × ℝ × ℝ

def unitSphere (p : Space) : Prop := p.1^2 + p.2.1^2 + p.2.2^2 = 1

abbrev S2 := {p : Space // unitSphere p}

def tangent (p w : Space) : Prop :=
  p.1*w.1 + p.2.1*w.2.1 + p.2.2*w.2.2 = 0

/-- The outward area form, evaluated on tangent vectors. -/
noncomputable def area (p u w : Space) : ℝ :=
  p.1*(u.2.1*w.2.2-u.2.2*w.2.1) + p.2.1*(u.2.2*w.1-u.1*w.2.2) +
    p.2.2*(u.1*w.2.1-u.2.1*w.1)

/-- On the sphere the smooth flow satisfies the Hamilton equation
with respect to the area form. Negative time supplies the inverse. -/
def Hamiltonian (F : Space → Space) : Prop :=
  ∃ (H : Space → ℝ) (X : Space → Space) (Φ : ℝ → Space → Space),
    ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ X ∧
    ContDiff ℝ ∞ (fun z : ℝ × Space => Φ z.1 z.2) ∧
    Φ 1 = F ∧ (∀ p, Φ 0 p = p) ∧
    (∀ s t p, Φ (s+t) p = Φ s (Φ t p)) ∧
    (∀ t p, unitSphere p → unitSphere (Φ t p)) ∧
    (∀ t p, HasDerivAt (fun r => Φ r p) (X (Φ t p)) t) ∧
    ∀ p, unitSphere p → tangent p (X p) ∧
      ∀ w, tangent p w →
        HasDerivAt (fun r : ℝ => H (p + r • w)) (area p (X p) w) 0

noncomputable def arc (q : ℝ × ℝ) (s : ℝ) : Space :=
  (q.1*Real.cos s-q.2*Real.sin s, q.1*Real.sin s+q.2*Real.cos s, 0)

/-- Count equatorial preimages. Each corresponds to one image point.
The angular derivative of the image height detects transversality. -/
def crossings (F : Space → Space) (n : ℕ) : Prop :=
  ∃ s : Finset (ℝ × ℝ), s.card = n ∧
    (∀ q, q ∈ s ↔ unitSphere (q.1,q.2,0) ∧ (F (q.1,q.2,0)).2.2 = 0) ∧
    ∀ q ∈ s, deriv (fun t => (F (arc q t)).2.2) 0 ≠ 0

def restrictsTo (F : Space → Space) (σ : Equiv.Perm S2) : Prop :=
  ∀ p : S2, F p.val = (σ p).val

def realizes (σ : Equiv.Perm S2) (n : ℕ) : Prop :=
  ∃ F : Space → Space, Hamiltonian F ∧ restrictsTo F σ ∧ crossings F n

theorem main :
    ¬ ∃ H : Subgroup (Equiv.Perm S2),
      ∀ σ n, realizes σ n → (σ ∈ H ↔ 2 < n) := by
  sorry

end OMA.S_mo_279991
