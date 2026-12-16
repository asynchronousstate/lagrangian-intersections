import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Hamiltonian shears on the cylinder and on the round sphere

A point of the base is a real pair (x,y) with x²+y²=1. The vertical coordinate
is p. The two parameters are the coefficients (a,b) of y(ax+b).
The Sphere section constructs complete Hamiltonian flows directly in
Cartesian coordinates. The rank-two Floer input is external.
-/

namespace EquatorShears
noncomputable section

abbrev Pair := ℝ × ℝ

def height (c q : Pair) : ℝ := q.2 * (c.1 * q.1 + c.2)
def slope (c q : Pair) : ℝ := q.1 * (c.1 * q.1 + c.2) - c.1 * q.2 ^ 2
def circle (θ : ℝ) : Pair := (Real.cos θ, Real.sin θ)
def potential (c : Pair) (θ : ℝ) : ℝ :=
  c.1 * (Real.cos θ)^2 / 2 + c.2 * Real.cos θ

/-- Hamilton's equation for the vertical speed in dθ ∧ dp coordinates. -/
theorem velocity (c : Pair) (θ : ℝ) :
    HasDerivAt (potential c) (-height c (circle θ)) θ := by
  unfold potential height circle
  convert ((((Real.hasDerivAt_cos θ).pow 2).const_mul c.1).div_const 2).add
    ((Real.hasDerivAt_cos θ).const_mul c.2) using 1 <;> first | rfl | ring_nf

theorem angular_derivative (c : Pair) (θ : ℝ) :
    HasDerivAt (fun t => height c (circle t)) (slope c (circle θ)) θ := by
  unfold height slope circle
  convert (Real.hasDerivAt_sin θ).mul
    (((Real.hasDerivAt_cos θ).const_mul c.1).add_const c.2) using 1 <;> first | rfl | ring_nf

def shear (c : Pair) (z : Pair × ℝ) : Pair × ℝ := (z.1, z.2 + height c z.1)

theorem compose (u v : Pair) : shear v ∘ shear u = shear (u+v) := by
  funext z
  simp only [Function.comp_apply, shear, height, Prod.fst_add, Prod.snd_add]
  congr 1
  ring

/-- The base point determines a unique point of the zero section.
It is counted exactly when its image has height zero. -/
def hit (c q : Pair) : Prop := q.1^2 + q.2^2 = 1 ∧ (shear c (q,0)).2 = 0

def transverseCount (c : Pair) (n : ℕ) : Prop :=
  ∃ s : Finset Pair, s.card = n ∧ (∀ q, q ∈ s ↔ hit c q) ∧
    ∀ q ∈ s, slope c q ≠ 0

lemma endpoints {x : ℝ} : x^2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have : (x-1)*(x+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h'
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

theorem two (b : ℝ) (hb : b ≠ 0) : transverseCount (0,b) 2 := by
  classical
  refine ⟨{(1,0),(-1,0)}, by norm_num, ?_, ?_⟩
  · rintro ⟨x,y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hit, shear,
      height, zero_mul, zero_add, mul_eq_zero, hb, or_false]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> norm_num
    · rintro ⟨h, rfl⟩
      norm_num at h
      rcases h with rfl | rfl <;> simp
  · intro q h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp [slope,hb]

/-- The roots on the circle are exactly (±1,0) and (t,±√(1−t²)). -/
theorem four (a t : ℝ) (ha : a ≠ 0) (ht : -1 < t) (ht' : t < 1) :
    transverseCount (a,-(a*t)) 4 := by
  classical
  let r := Real.sqrt (1 - t^2)
  have hr : 0 < 1 - t^2 := by nlinarith
  have rp : 0 < r := Real.sqrt_pos.2 hr
  have rs : r^2 = 1 - t^2 := Real.sq_sqrt hr.le
  have hn : r ≠ -r := by linarith
  have t1 := ne_of_lt ht'
  have t2 := ne_of_gt ht
  refine ⟨{(1,0),(-1,0),(t,r),(t,-r)}, ?_, ?_, ?_⟩
  · norm_num [Finset.card_insert_of_notMem, t1.symm, t2.symm, hn]
  · rintro ⟨x,y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hit, shear,
      height, zero_add]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
        constructor <;> nlinarith
    · rintro ⟨hxy,h⟩
      rcases mul_eq_zero.mp h with hy | hx
      · subst y
        norm_num at hxy
        rcases hxy with rfl | rfl <;> simp
      · have hxt : x = t := mul_left_cancel₀ ha (by linarith)
        subst x
        have hprod : (y-r)*(y+r) = 0 := by nlinarith
        rcases mul_eq_zero.mp hprod with hy | hy
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, by linarith⟩))
  · intro q h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · change 1*(a*1 + -(a*t)) - a*0^2 ≠ 0
      convert mul_ne_zero ha (sub_ne_zero.mpr t1.symm) using 1
      ring
    · change -1*(a*(-1) + -(a*t)) - a*0^2 ≠ 0
      convert mul_ne_zero ha (show 1+t ≠ 0 by linarith) using 1
      ring
    · simp [slope, ha, rp.ne']
    · simp [slope, ha, rp.ne']

theorem example_442 (ε : ℝ) (he : 0 < ε) :
    ∃ u v : Pair, u = (2*ε,0) ∧ v = (-2*ε,ε/2) ∧
      shear v ∘ shear u = shear (u+v) ∧
      transverseCount u 4 ∧ transverseCount v 4 ∧ transverseCount (u+v) 2 := by
  refine ⟨(2*ε,0), (-2*ε,ε/2), rfl, rfl, compose _ _, ?_, ?_, ?_⟩
  · simpa using four (2*ε) 0 (by linarith) (by norm_num) (by norm_num)
  · rw [show ε/2 = -((-2*ε)*(1/4)) by ring]
    exact four (-2*ε) (1/4) (by linarith) (by norm_num) (by norm_num)
  · change transverseCount (2*ε + -2*ε,0 + ε/2) 2
    rw [show 2*ε + -2*ε = 0 by ring, zero_add]
    exact two _ (by linarith)

/-- No assignment to degenerate shears can restore closure. The external
choice of threshold enters only through the two transverse cases. -/
theorem not_closed (E : Set ((Pair × ℝ) → (Pair × ℝ)))
    (inc : ∀ c, transverseCount c 4 → shear c ∈ E)
    (exc : ∀ c, transverseCount c 2 → shear c ∉ E) :
    ∃ f ∈ E, ∃ g ∈ E, g ∘ f ∉ E := by
  obtain ⟨u,v,_,_,hc,hu,hv,hw⟩ := example_442 1 zero_lt_one
  exact ⟨shear u, inc _ hu, shear v, inc _ hv, hc.symm ▸ exc _ hw⟩

namespace Sphere
open scoped ContDiff

abbrev Space := ℝ × ℝ × ℝ
def unitSphere (p : Space) : Prop := p.1^2 + p.2.1^2 + p.2.2^2 = 1
def tangent (p w : Space) : Prop := p.1*w.1 + p.2.1*w.2.1 + p.2.2*w.2.2 = 0
def area (p u w : Space) : ℝ :=
  p.1*(u.2.1*w.2.2-u.2.2*w.2.1) + p.2.1*(u.2.2*w.1-u.1*w.2.2) +
    p.2.2*(u.1*w.2.1-u.2.1*w.1)

def speed (c : Pair) (x : ℝ) := c.1*x + c.2
def energy (c : Pair) (p : Space) := c.1 * p.1^2 / 2 + c.2*p.1
def field (c : Pair) (p : Space) : Space :=
  (0, -(speed c p.1)*p.2.2, speed c p.1*p.2.1)

def rot (c : Pair) (t : ℝ) (p : Space) : Space :=
  let a := t * speed c p.1
  (p.1, p.2.1*Real.cos a - p.2.2*Real.sin a, p.2.1*Real.sin a + p.2.2*Real.cos a)

/-- An ambient smooth autonomous flow restricting to the sphere. The group
law gives the inverse at negative time. The last condition is the equation
ι_X ω = dH evaluated on every tangent vector using ambient extensions. -/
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

lemma add_time (c : Pair) (s t : ℝ) (p : Space) :
    rot c (s+t) p = rot c s (rot c t p) := by
  simp only [rot, add_mul, Real.sin_add, Real.cos_add, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩ <;> ring

lemma add_parameters (a b : Pair) :
    rot b 1 ∘ rot a 1 = rot (a+b) 1 := by
  funext p
  have h : speed (a+b) p.1 = speed a p.1 + speed b p.1 := by
    simp only [speed, Prod.fst_add, Prod.snd_add]
    ring
  simp only [Function.comp_apply, rot, one_mul, h, Real.sin_add, Real.cos_add, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩ <;> ring

lemma stays (c : Pair) (t : ℝ) (p : Space) (hp : unitSphere p) :
    unitSphere (rot c t p) := by
  unfold unitSphere at *
  simp only [rot]
  linear_combination hp + (p.2.1^2 + p.2.2^2) *
    (Real.sin_sq_add_cos_sq (t * speed c p.1))

lemma ode (c : Pair) (t : ℝ) (p : Space) :
    HasDerivAt (fun r => rot c r p) (field c (rot c t p)) t := by
  have h := (hasDerivAt_id' t).mul_const (speed c p.1)
  have hy := (h.cos.const_mul p.2.1).sub (h.sin.const_mul p.2.2)
  have hz := (h.sin.const_mul p.2.1).add (h.cos.const_mul p.2.2)
  convert (hasDerivAt_const t p.1).prodMk (hy.prodMk hz) using 1
  all_goals first | rfl | (simp only [field, rot, Prod.mk.injEq]; refine ⟨trivial, ?_, ?_⟩ <;> ring)

lemma area_identity (c : Pair) (p w : Space) (hp : unitSphere p) (hw : tangent p w) :
    area p (field c p) w = speed c p.1 * w.1 := by
  unfold unitSphere at hp
  unfold tangent at hw
  simp only [area, field]
  linear_combination (speed c p.1 * w.1) * hp - (speed c p.1 * p.1) * hw

theorem hamiltonian (c : Pair) : Hamiltonian (rot c 1) := by
  refine ⟨energy c, field c, rot c, ?_, ?_, ?_, rfl, ?_, add_time c, stays c, ode c, ?_⟩
  · unfold energy
    fun_prop
  · unfold field speed
    fun_prop
  · simp only [rot, speed]
    fun_prop
  · intro p
    simp [rot]
  · intro p hp
    constructor
    · simp only [tangent, field]
      ring
    · intro w hw
      rw [area_identity c p w hp hw]
      have h := ((hasDerivAt_id' (0:ℝ)).mul_const w.1).const_add p.1
      simp only [energy, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      convert (((h.pow 2).const_mul c.1).div_const 2).add (h.const_mul c.2) using 1
      all_goals first | rfl | (unfold speed; ring)

/-- A parametrization of the equator through q with angular speed one. -/
def arc (q : Pair) (s : ℝ) : Space :=
  (q.1*Real.cos s-q.2*Real.sin s, q.1*Real.sin s+q.2*Real.cos s, 0)

/-- The points are counted on the actual equator, once per preimage.
For a diffeomorphism this also counts the distinct images. The derivative
of the height along the moving equator tests transversality at its zeros. -/
def crossings (F : Space → Space) (n : ℕ) : Prop :=
  ∃ s : Finset Pair, s.card = n ∧
    (∀ q, q ∈ s ↔ unitSphere (q.1,q.2,0) ∧ (F (q.1,q.2,0)).2.2 = 0) ∧
    ∀ q ∈ s, deriv (fun t => (F (arc q t)).2.2) 0 ≠ 0

lemma arc_derivative (c q : Pair) :
    deriv (fun t => (rot c 1 (arc q t)).2.2) 0 =
    q.1*Real.sin (speed c q.1) - c.1*q.2^2 * Real.cos (speed c q.1) := by
  have hs := Real.hasDerivAt_sin 0
  have hc := Real.hasDerivAt_cos 0
  have hx := (hc.const_mul q.1).sub (hs.const_mul q.2)
  have hy := (hs.const_mul q.1).add (hc.const_mul q.2)
  have h := hy.mul (((hx.const_mul c.1).add_const c.2).sin)
  simp only [rot, arc, one_mul, zero_mul, add_zero, speed]
  apply HasDerivAt.deriv
  convert h using 1
  all_goals first | rfl | (simp; ring)

lemma small_sin {r : ℝ} (h : |r| < 2) : Real.sin r = 0 ↔ r = 0 := by
  have ht := Real.two_le_pi
  have ha := abs_lt.mp h
  constructor
  · intro he
    rcases lt_trichotomy r 0 with hn | hz | hp
    · exact False.elim ((Real.sin_neg_of_neg_of_neg_pi_lt hn (by linarith)).ne he)
    · exact hz
    · exact False.elim ((Real.sin_pos_of_pos_of_lt_pi hp (by linarith)).ne' he)
  · rintro rfl
    exact Real.sin_zero

lemma speed_bound {c q : Pair} (hc : |c.1| + |c.2| < 2) (hq : q.1^2 + q.2^2 = 1) :
    |speed c q.1| < 2 := by
  have hx : |q.1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg q.2], by nlinarith [sq_nonneg q.2]⟩
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  rw [abs_mul]
  nlinarith [abs_nonneg c.1]

theorem lift_count {c : Pair} {n : ℕ} (hc : |c.1| + |c.2| < 2)
    (ht : transverseCount c n) : crossings (rot c 1) n := by
  obtain ⟨s, sc, hm, hd⟩ := ht
  refine ⟨s, sc, ?_, ?_⟩
  · intro q
    rw [hm]
    simp only [hit, unitSphere, shear, height, rot, one_mul, zero_add, zero_mul,
      add_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
    apply and_congr_right
    intro hq
    rw [mul_eq_zero, mul_eq_zero, small_sin (speed_bound hc hq)]
    rfl
  · intro q hq
    rw [arc_derivative]
    have h := (hm q).mp hq
    have hs := small_sin (speed_bound hc h.1)
    have hv : q.2 * speed c q.1 = 0 := by
      simpa only [shear, zero_add, height, speed] using h.2
    have hd' : q.1 * speed c q.1 - c.1*q.2^2 ≠ 0 := hd q hq
    rcases mul_eq_zero.mp hv with hy | hx
    · simp only [hy, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_mul, sub_zero] at hd' ⊢
      exact mul_ne_zero (left_ne_zero_of_mul hd') (mt hs.mp (right_ne_zero_of_mul hd'))
    · simpa only [hx, Real.sin_zero, Real.cos_zero, mul_one] using hd'

/-- Three actual Hamiltonian diffeomorphisms of the round sphere. The
second after the first is the third. There are no geometric hypotheses. -/
theorem sphere_442 :
    ∃ f g : Space → Space, Hamiltonian f ∧ Hamiltonian g ∧ Hamiltonian (g ∘ f) ∧
      crossings f 4 ∧ crossings g 4 ∧ crossings (g ∘ f) 2 := by
  obtain ⟨a,b,ha,hb,_,hu,hv,hw⟩ := example_442 (1/2) (by norm_num)
  refine ⟨rot a 1, rot b 1, hamiltonian a, hamiltonian b, ?_, ?_, ?_, ?_⟩
  · rw [add_parameters]
    exact hamiltonian _
  · exact lift_count (by rw [ha]; norm_num) hu
  · exact lift_count (by rw [hb]; norm_num) hv
  · rw [add_parameters]
    exact lift_count (by rw [ha,hb]; norm_num [Prod.fst_add, Prod.snd_add]) hw

theorem no_closure (E : Set (Space → Space))
    (inc : ∀ f, Hamiltonian f → crossings f 4 → f ∈ E)
    (exc : ∀ f, Hamiltonian f → crossings f 2 → f ∉ E) :
    ∃ f ∈ E, ∃ g ∈ E, g ∘ f ∉ E := by
  obtain ⟨f,g,hf,hg,hgf,pf,pg,pgf⟩ := sphere_442
  exact ⟨f, inc _ hf pf, g, inc _ hg pg, exc _ hgf pgf⟩

end Sphere

end

#print axioms EquatorShears.velocity
#print axioms EquatorShears.angular_derivative
#print axioms EquatorShears.example_442
#print axioms EquatorShears.not_closed
#print axioms EquatorShears.Sphere.hamiltonian
#print axioms EquatorShears.Sphere.sphere_442
#print axioms EquatorShears.Sphere.no_closure

end EquatorShears
