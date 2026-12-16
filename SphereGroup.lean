import Shears
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# The equator obstruction on permutations of the actual sphere

The external geometric input for the Floer interpretation is that the
self-Floer rank of the equator over F₂ is two. We prove that no subgroup
of permutations of S² agrees with this threshold even if agreement is
required only for the transverse autonomous Hamiltonian maps below.
-/

namespace EquatorShears.Sphere

abbrev S2 := {p : Space // unitSphere p}

def restrictsTo (F : Space → Space) (σ : Equiv.Perm S2) : Prop :=
  ∀ p : S2, F p.val = (σ p).val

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

/-- Witnessed by a smooth Hamiltonian time-one map. No restriction is put
on permutations outside the range of this predicate. -/
def realizes (σ : Equiv.Perm S2) (n : ℕ) : Prop :=
  ∃ F : Space → Space, Hamiltonian F ∧ restrictsTo F σ ∧ crossings F n

/-- The integer does not depend on which ambient formula realizes σ. -/
theorem unique_count {σ : Equiv.Perm S2} {m n : ℕ}
    (hm : realizes σ m) (hn : realizes σ n) : m = n := by
  obtain ⟨F,_,hf,s,hs,sm,_⟩ := hm
  obtain ⟨G,_,hg,t,ht,tm,_⟩ := hn
  have hst : s = t := by
    ext q
    rw [sm, tm]
    apply and_congr_right
    intro hq
    let p : S2 := ⟨(q.1,q.2,0), hq⟩
    have he : F (q.1,q.2,0) = G (q.1,q.2,0) := (hf p).trans (hg p).symm
    rw [he]
  exact hs.symm.trans ((congrArg Finset.card hst).trans ht)

theorem perm_442 :
    ∃ σ τ : Equiv.Perm S2, realizes σ 4 ∧ realizes τ 4 ∧ realizes (τ * σ) 2 := by
  obtain ⟨F,G,hf,hg,hgf,cf,cg,cgf⟩ := sphere_442
  obtain ⟨σ,hs⟩ := perm_exists hf
  obtain ⟨τ,ht⟩ := perm_exists hg
  refine ⟨σ,τ,⟨F,hf,hs,cf⟩,⟨G,hg,ht,cg⟩,G ∘ F,hgf,?_,cgf⟩
  intro p
  change G (F p.val) = (τ (σ p)).val
  rw [hs, ht]

/-- There is no subgroup with the prescribed membership rule. In
particular no handling of singular intersections can restore closure. -/
theorem no_subgroup :
    ¬ ∃ H : Subgroup (Equiv.Perm S2),
      ∀ σ n, realizes σ n → (σ ∈ H ↔ 2 < n) := by
  rintro ⟨H,rule⟩
  obtain ⟨σ,τ,hσ,hτ,hτσ⟩ := perm_442
  have mσ := (rule σ 4 hσ).mpr (by decide)
  have mτ := (rule τ 4 hτ).mpr (by decide)
  exact (Nat.lt_irrefl 2) ((rule _ _ hτσ).mp (H.mul_mem mτ mσ))

def aboveTwo : Set (Equiv.Perm S2) := {σ | ∃ n, 2 < n ∧ realizes σ n}

theorem aboveTwo_not_closed :
    ∃ σ ∈ aboveTwo, ∃ τ ∈ aboveTwo, τ * σ ∉ aboveTwo := by
  obtain ⟨σ,τ,hσ,hτ,hτσ⟩ := perm_442
  refine ⟨σ,⟨4,by decide,hσ⟩,τ,⟨4,by decide,hτ⟩,?_⟩
  rintro ⟨n,hn,h⟩
  exact (Nat.ne_of_lt hn) (unique_count hτσ h)

#print axioms EquatorShears.Sphere.perm_442
#print axioms EquatorShears.Sphere.unique_count
#print axioms EquatorShears.Sphere.no_subgroup
#print axioms EquatorShears.Sphere.aboveTwo_not_closed

end EquatorShears.Sphere
