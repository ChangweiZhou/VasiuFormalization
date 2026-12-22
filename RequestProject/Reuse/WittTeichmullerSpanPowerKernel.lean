import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Algebra.Operations

noncomputable section
namespace VasiuICM
open scoped Pointwise
variable (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B]
variable (f : A →+* WittVector p B) (g : A →+* B) (s : Set A) (J : Ideal B)

/-- Only multiplicative products of generators are considered here; no continuity is used. -/
theorem wittTeichmuller_setPower_formula
    (hf : ∀ x ∈ s, f x = WittVector.teichmuller p (g x))
    (hg : ∀ x ∈ s, g x ∈ J) (n : ℕ) :
    ∀ x ∈ s^n, f x = WittVector.teichmuller p (g x) ∧ g x ∈ J^n := by
  induction n with
  | zero =>
    intro x hx
    have hx1 : x = 1 := by simpa only [pow_zero,Set.mem_one] using! hx
    subst x
    constructor
    · simp only [map_one]
    · simp
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨hfa,hga⟩ := ih a ha
    constructor
    · rw [map_mul,hfa,hf b hb,map_mul,map_mul]
    · have hm := Ideal.mul_mem_mul hga (hg b hb)
      simpa only [map_mul,pow_succ] using! hm

/-- Nilpotence in the target kills the indicated power of the source generator ideal. -/
theorem wittTeichmuller_spanPower_le_kernel
    (hf : ∀ x ∈ s, f x = WittVector.teichmuller p (g x))
    (hg : ∀ x ∈ s, g x ∈ J) (n : ℕ) (hJ : J^n = ⊥) :
    (Ideal.span s)^n ≤ RingHom.ker f := by
  change (Submodule.span A s)^n ≤ RingHom.ker f
  rw [Submodule.span_pow]
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨hfx,hgx⟩ := wittTeichmuller_setPower_formula p A B f g s J hf hg n x hx
  have hz : g x = 0 := by
    have hb : g x ∈ (⊥ : Ideal B) := hJ ▸ hgx
    exact Ideal.mem_bot.mp hb
  change f x = 0
  rw [hfx,hz,WittVector.teichmuller_zero]
end VasiuICM
