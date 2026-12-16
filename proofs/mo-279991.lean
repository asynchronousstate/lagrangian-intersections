import OMAStatements.S_mo_279991

/-!
Credit: @asynchronousstate
Source: https://mathoverflow.net/questions/279991/excessive-lagrangian-intersection
Proposed subgroup clause only. The Hamiltonians are x²/2 and x/4 − x²/2.
Their flows commute because each is a rotation preserving x.
-/

open OMA.S_mo_279991
open scoped ContDiff
noncomputable section
namespace EquatorProof

abbrev Pair := ℝ × ℝ

def height (c q : Pair) : ℝ := q.2 * (c.1 * q.1 + c.2)
def slope (c q : Pair) : ℝ := q.1 * (c.1 * q.1 + c.2) - c.1 * q.2 ^ 2

def shear (c : Pair) (z : Pair × ℝ) : Pair × ℝ := (z.1, z.2 + height c z.1)

/-- The base point determines a unique point of the zero section.
It is counted exactly when its image has height zero. -/
def hit (c q : Pair) : Prop := q.1^2 + q.2^2 = 1 ∧ (shear c (q,0)).2 = 0

def transverseCount (c : Pair) (n : ℕ) : Prop :=
  ∃ s : Finset Pair, s.card = n ∧ (∀ q, q ∈ s ↔ hit c q) ∧
    ∀ q ∈ s, slope c q ≠ 0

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

def speed (c : Pair) (x : ℝ) := c.1*x + c.2
def energy (c : Pair) (p : Space) := c.1 * p.1^2 / 2 + c.2*p.1
def field (c : Pair) (p : Space) : Space :=
  (0, -(speed c p.1)*p.2.2, speed c p.1*p.2.1)

def rot (c : Pair) (t : ℝ) (p : Space) : Space :=
  let a := t * speed c p.1
  (p.1, p.2.1*Real.cos a - p.2.2*Real.sin a, p.2.1*Real.sin a + p.2.2*Real.cos a)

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

theorem sphere_442 :
    ∃ f g : Space → Space, Hamiltonian f ∧ Hamiltonian g ∧ Hamiltonian (g ∘ f) ∧
      crossings f 4 ∧ crossings g 4 ∧ crossings (g ∘ f) 2 := by
  let u : Pair := (1, 0)
  let v : Pair := (-1, 1/4)
  have hu : transverseCount u 4 := by
    simpa [u] using four 1 0 one_ne_zero (by norm_num) (by norm_num)
  have hv : transverseCount v 4 := by
    simpa [v] using four (-1) (1/4) (by norm_num) (by norm_num) (by norm_num)
  have hw : transverseCount (u+v) 2 := by
    rw [show u+v = (0,1/4) from by ext <;> norm_num [u,v]]
    exact two _ (by norm_num)
  refine ⟨rot u 1, rot v 1, hamiltonian u, hamiltonian v, ?_, ?_, ?_, ?_⟩
  · rw [add_parameters]
    exact hamiltonian _
  · exact lift_count (by norm_num [u]) hu
  · exact lift_count (by norm_num [v]) hv
  · rw [add_parameters]
    exact lift_count (by norm_num [u,v,Prod.fst_add,Prod.snd_add]) hw

theorem perm_exists {F : Space → Space} (hf : Hamiltonian F) :
    ∃ σ : Equiv.Perm S2, restrictsTo F σ := by
  obtain ⟨_,_,Φ,_,_,_,rfl,h₀,hadd,hs,_,_⟩ := hf
  let σ : Equiv.Perm S2 :=
    { toFun := fun p => ⟨Φ 1 p.val, hs 1 p.val p.property⟩
      invFun := fun p => ⟨Φ (-1) p.val, hs (-1) p.val p.property⟩
      left_inv := by
        intro p
        apply Subtype.ext
        change Φ (-1) (Φ 1 p.val) = p.val
        rw [← hadd, neg_add_cancel, h₀]
      right_inv := by
        intro p
        apply Subtype.ext
        change Φ 1 (Φ (-1) p.val) = p.val
        rw [← hadd, add_neg_cancel, h₀] }
  exact ⟨σ, fun _ => rfl⟩

theorem perm_442 :
    ∃ σ τ : Equiv.Perm S2, realizes σ 4 ∧ realizes τ 4 ∧ realizes (τ * σ) 2 := by
  obtain ⟨F,G,hf,hg,hgf,cf,cg,cgf⟩ := sphere_442
  obtain ⟨σ,hs⟩ := perm_exists hf
  obtain ⟨τ,ht⟩ := perm_exists hg
  refine ⟨σ,τ,⟨F,hf,hs,cf⟩,⟨G,hg,ht,cg⟩,G ∘ F,hgf,?_,cgf⟩
  intro p
  change G (F p.val) = (τ (σ p)).val
  rw [hs, ht]

end EquatorProof

theorem OMA.solution : type_of% @OMA.S_mo_279991.main := by
  rintro ⟨H,rule⟩
  obtain ⟨σ,τ,hσ,hτ,hτσ⟩ := EquatorProof.perm_442
  have mσ := (rule σ 4 hσ).mpr (by decide)
  have mτ := (rule τ 4 hτ).mpr (by decide)
  exact (Nat.lt_irrefl 2) ((rule _ _ hτσ).mp (H.mul_mem mτ mσ))

end
