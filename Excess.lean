import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Products of maps with many intersections

Local mathematical development for @asynchronousstate, inspired by
https://mathoverflow.net/questions/279991/excessive-lagrangian-intersection.

This file proves a general group-action theorem with explicit hypotheses and
a separate rank calculation. The smooth Hamiltonian constructions supplying
the hypotheses are presented in the accompanying text, outside Lean.
-/

namespace Excess

section Action

variable {G X : Type*} [Group G] [MulAction G X]

/-- The g-image of each point of s is in L, so s marks distinct points
of L whose images are also in L. This works for infinite intersections. -/
def Many (L : Set X) (n : ℕ) (g : G) : Prop :=
  ∃ s : Finset X, s.card = n ∧ ∀ x ∈ s, x ∈ L ∧ g • x ∈ L

/-- Move a single point to another with arbitrarily small cost while
fixing a prescribed finite set. No condition refers to intersection counts. -/
def MoveOne (cost : G → ℝ) (X : Type*) [MulAction G X] : Prop :=
  ∀ (s : Finset X) (x y : X), x ∉ s → y ∉ s → ∀ ε : ℝ, 0 < ε →
    ∃ h : G, cost h < ε ∧ h • x = y ∧ ∀ p ∈ s, h • p = p

/-- A perturbation lemma relative to finitely many fixed points.
In the geometric application R(g) means that gL is transverse to L. -/
def Regularize (cost : G → ℝ) (X : Type*) [MulAction G X] (R : G → Prop) : Prop :=
  ∀ (s : Finset X) (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ k : G, cost k < ε ∧ (∀ p ∈ s, k • p = p) ∧ ∀ f ∈ F, R (k * f)

lemma act_inj (g : G) : Function.Injective (fun x : X => g • x) := by
  intro x y h
  simpa only [inv_smul_smul] using congrArg (fun z : X => g⁻¹ • z) h

lemma Many.inv {L : Set X} {n : ℕ} {g : G} (h : Many L n g) : Many L n g⁻¹ := by
  classical
  obtain ⟨s, hs, hm⟩ := h
  refine ⟨s.image (fun x => g • x), (Finset.card_image_of_injective s (act_inj g)).trans hs, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨(hm x hx).2, by simpa only [inv_smul_smul] using (hm x hx).1⟩

variable {cost : G → ℝ} {L : Set X} {R : G → Prop}

/-- Inductively send a whole finite configuration into L. Each new point
uses half of the current budget. The old marked images remain fixed. -/
theorem compress (zero : cost 1 = 0) (sub : ∀ a b, cost (a * b) ≤ cost a + cost b)
    (move : MoveOne cost X) (infL : L.Infinite) (s : Finset X) :
    ∀ ε : ℝ, 0 < ε → ∃ h : G, cost h < ε ∧ ∀ x ∈ s, h • x ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    exact ⟨1, by simpa only [zero] using he, by simp⟩
  | @insert x s hx ih =>
    intro ε he
    have ep := half_pos he
    obtain ⟨h, hh, him⟩ := ih (ε/2) ep
    let t := s.image (fun z => h • z)
    have out : h • x ∉ t := by
      intro hm
      obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hm
      exact hx ((act_inj h heq) ▸ hz)
    obtain ⟨y, hy, hyt⟩ := infL.exists_notMem_finset t
    obtain ⟨k, hk, hxy, fixed⟩ := move t (h • x) y out hyt (ε/2) ep
    refine ⟨k*h, by linarith [sub k h], ?_⟩
    intro z hz
    rw [mul_smul]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [hxy]
      exact hy
    · rw [fixed (h • z) (Finset.mem_image_of_mem _ hz)]
      exact him z hz

/-- A single small left multiplier works for every element of a finite list.
Overlaps among target images cause no problem, since the marked points from
the union are moved just once. -/
theorem simultaneous (zero : cost 1 = 0) (sub : ∀ a b, cost (a*b) ≤ cost a + cost b)
    (move : MoveOne cost X) (reg : Regularize cost X R) (infL : L.Infinite)
    (F : Finset G) (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : G, cost δ < ε ∧ ∀ f ∈ F, R (δ * f) ∧ Many L n (δ * f) := by
  classical
  obtain ⟨s, hs, sn⟩ := infL.exists_subset_card_eq n
  let t := (F ×ˢ s).image (fun z => z.1 • z.2)
  have ep := half_pos he
  obtain ⟨h, hh, hmove⟩ := compress zero sub move infL t (ε/2) ep
  obtain ⟨k, hk, hfix, hr⟩ := reg (t.image (fun x => h • x))
    (F.image (fun f => h*f)) (ε/2) ep
  refine ⟨k*h, by linarith [sub k h], ?_⟩
  intro f hf
  rw [mul_assoc]
  refine ⟨hr (h*f) (Finset.mem_image_of_mem _ hf), s, sn, ?_⟩
  intro x hx
  have hin : f • x ∈ t := Finset.mem_image.mpr ⟨(f,x), Finset.mem_product.mpr ⟨hf,hx⟩, rfl⟩
  refine ⟨hs hx, ?_⟩
  rw [mul_smul, mul_smul, hfix _ (Finset.mem_image_of_mem _ hin)]
  exact hmove _ hin

/-- Perturb any chosen factorization a*b without changing the product.
The same small multiplier goes into the second factor and its inverse
goes into the first. -/
theorem refactor (zero : cost 1 = 0) (sub : ∀ a b, cost (a*b) ≤ cost a + cost b)
    (move : MoveOne cost X) (reg : Regularize cost X R)
    (invr : ∀ g, R g → R g⁻¹) (infL : L.Infinite)
    (a b : G) (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : G, cost δ < ε ∧ (a * δ⁻¹) * (δ * b) = a * b ∧
      (R (a * δ⁻¹) ∧ Many L n (a * δ⁻¹)) ∧ (R (δ * b) ∧ Many L n (δ * b)) := by
  classical
  obtain ⟨δ, hd, h⟩ := simultaneous zero sub move reg infL {a⁻¹, b} n ε he
  have ha := h a⁻¹ (by simp)
  refine ⟨δ, hd, by simp [mul_assoc], ?_, h b (by simp)⟩
  simpa only [mul_inv_rev, inv_inv] using And.intro (invr _ ha.1) ha.2.inv

/-- Any convention E that includes regular maps above a fixed threshold
can be a subgroup only if every map meets that convention. -/
theorem subgroup_iff_all (zero : cost 1 = 0) (sub : ∀ a b, cost (a*b) ≤ cost a + cost b)
    (move : MoveOne cost X) (reg : Regularize cost X R)
    (invr : ∀ g, R g → R g⁻¹) (infL : L.Infinite)
    (n : ℕ) (E : Set G) (contains : ∀ g, R g → Many L n g → g ∈ E) :
    (∃ H : Subgroup G, (H : Set G) = E) ↔ E = Set.univ := by
  constructor
  · rintro ⟨H, rfl⟩
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨δ, _, prod, h₁, h₂⟩ :=
      refactor zero sub move reg invr infL 1 g n 1 zero_lt_one
    have hm := H.mul_mem (contains _ h₁.1 h₁.2) (contains _ h₂.1 h₂.2)
    rw [prod, one_mul] at hm
    exact hm
  · intro h
    exact ⟨⊤, h.symm⟩

/-- Number of preimages in L of points in L. The action of g is injective,
so transporting this finite set by g counts precisely L ∩ gL. -/
def Count (L : Set X) (n : ℕ) (g : G) : Prop :=
  ∃ s : Finset X, s.card = n ∧ ∀ x, x ∈ s ↔ x ∈ L ∧ g • x ∈ L

theorem Count.many_iff {g : G} {n m : ℕ} (hc : Count L n g) :
    Many L m g ↔ m ≤ n := by
  obtain ⟨s, hs, hmem⟩ := hc
  subst n
  constructor
  · rintro ⟨t, rfl, ht⟩
    exact Finset.card_le_card (fun x hx => (hmem x).mpr (ht x hx))
  · intro hm
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hm
    exact ⟨t, ht, fun x hx => (hmem x).mp (hts hx)⟩

/-- If the chosen threshold is attained once, exhibit factors witnessing
failure of closure, with the first factor arbitrarily small. No condition
is imposed on the nonregular elements of E. -/
theorem obstruction (zero : cost 1 = 0) (sub : ∀ a b, cost (a*b) ≤ cost a + cost b)
    (move : MoveOne cost X) (reg : Regularize cost X R)
    (invr : ∀ g, R g → R g⁻¹) (infL : L.Infinite)
    (b : ℕ) (E : Set G) (spec : ∀ g, R g → (g ∈ E ↔ Many L (b+1) g))
    (g : G) (rg : R g) (cg : Count L b g) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : G, cost δ < ε ∧ δ⁻¹ ∈ E ∧ δ*g ∈ E ∧ δ⁻¹ * (δ*g) = g ∧ g ∉ E := by
  obtain ⟨δ, hd, _, h₁, h₂⟩ := refactor zero sub move reg invr infL 1 g (b+1) ε he
  rw [one_mul] at h₁
  refine ⟨δ, hd, (spec _ h₁.1).mpr h₁.2, (spec _ h₂.1).mpr h₂.2, by simp, ?_⟩
  rw [spec g rg, cg.many_iff]
  exact Nat.not_succ_le_self b

end Action

section Differential

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The image inside the cycles, for a square-zero endomorphism. -/
def boundaries (d : V →ₗ[K] V) : Submodule K (LinearMap.ker d) :=
  (LinearMap.range d).comap (LinearMap.ker d).subtype

noncomputable def betti (d : V →ₗ[K] V) : ℕ :=
  Module.finrank K ((LinearMap.ker d) ⧸ boundaries d)

variable [FiniteDimensional K V]

theorem excess_dimension (d : V →ₗ[K] V) (sq : ∀ v, d (d v) = 0) :
    Module.finrank K V = betti d + 2 * Module.finrank K (LinearMap.range d) := by
  have le : LinearMap.range d ≤ LinearMap.ker d := by
    rintro _ ⟨v, rfl⟩
    exact LinearMap.mem_ker.mpr (sq v)
  have heq : (boundaries d).map (LinearMap.ker d).subtype = LinearMap.range d := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, le hx⟩, hx, rfl⟩
  have h := Submodule.finrank_map_subtype_eq (LinearMap.ker d) (boundaries d)
  rw [heq] at h
  have h₂ := Submodule.finrank_quotient_add_finrank (boundaries d)
  have h₃ := LinearMap.finrank_range_add_finrank_ker d
  unfold betti
  omega

theorem excess_iff (d : V →ₗ[K] V) (sq : ∀ v, d (d v) = 0) :
    betti d < Module.finrank K V ↔ d ≠ 0 := by
  have h := excess_dimension d sq
  have hz : Module.finrank K (LinearMap.range d) = 0 ↔ d = 0 := by
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  rw [Ne, ← hz]
  omega

/-- If the chain dimension counts precisely the intersection points, the
strict geometric threshold is equivalent to a nonzero differential. -/
theorem count_excess_iff {G X : Type*} [Group G] [MulAction G X]
    {L : Set X} {g : G} (d : V →ₗ[K] V) (sq : ∀ v, d (d v) = 0)
    (hc : Count L (Module.finrank K V) g) : Many L (betti d + 1) g ↔ d ≠ 0 := by
  rw [hc.many_iff, ← excess_iff d sq]
  exact Iff.rfl

end Differential

#print axioms Excess.simultaneous
#print axioms Excess.refactor
#print axioms Excess.subgroup_iff_all
#print axioms Excess.obstruction
#print axioms Excess.excess_dimension
#print axioms Excess.count_excess_iff

end Excess
