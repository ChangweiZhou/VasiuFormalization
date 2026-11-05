import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Ideal.Maps

/-! Actual split nilpotent test algebras. The N*N term is retained.
Nilpotence is imposed on the augmentation ideal, not by replacing N with
its square-zero approximation. This is a test-ring construction only. -/
namespace VasiuNilpotentSplitTest

variable (A N : Type*) [CommRing A] [NonUnitalCommRing N]
  [Module A N] [IsScalarTower A N N] [SMulCommClass A N N]

abbrev TestAlgebra := Unitization A N

def augmentation : TestAlgebra A N →+* A := (Unitization.fstHom A N).toRingHom

def sectionMap : A →+* TestAlgebra A N := Unitization.inlRingHom A N

@[simp] theorem augmentation_section (a : A) :
    augmentation A N (sectionMap A N a) = a := rfl

theorem augmentation_section_comp :
    (augmentation A N).comp (sectionMap A N) = RingHom.id A := by
  ext a
  rfl

theorem augmentation_surjective : Function.Surjective (augmentation A N) :=
  fun a => ⟨sectionMap A N a, rfl⟩

theorem section_injective : Function.Injective (sectionMap A N) :=
  Unitization.inl_injective

/-- The canonical additive splitting, including the actual N-coordinate. -/
def additiveSplitting : TestAlgebra A N ≃+ A × N := Unitization.addEquiv A N

/-- This formula explicitly retains the product of the nonunital algebra. -/
theorem multiplication_snd (x y : TestAlgebra A N) :
    (x * y).snd = x.fst • y.snd + y.fst • x.snd + x.snd * y.snd := rfl

theorem augmentation_kernel_iff (x : TestAlgebra A N) :
    x ∈ RingHom.ker (augmentation A N) ↔ x.fst = 0 := Iff.rfl

/-- Every element of the augmentation ideal is exactly an N-coordinate. -/
theorem augmentation_kernel_coordinates (x : TestAlgebra A N) :
    x ∈ RingHom.ker (augmentation A N) ↔ ∃ y : N, x = (y : Unitization A N) := by
  constructor
  · intro hx
    refine ⟨x.snd, ?_⟩
    apply Unitization.ext
    · exact hx
    · rfl
  · rintro ⟨y, rfl⟩
    rfl

/-- A split injection transports the characteristic without extra assumptions on N. -/
theorem characteristic (p : ℕ) [CharP A p] : CharP (TestAlgebra A N) p :=
  charP_of_injective_ringHom (section_injective A N) p

variable {k : Type*} [CommRing k]

def residue (ρ : A →+* k) : TestAlgebra A N →+* k :=
  ρ.comp (augmentation A N)

theorem residue_surjective (ρ : A →+* k) (hρ : Function.Surjective ρ) :
    Function.Surjective (residue A N ρ) :=
  hρ.comp (augmentation_surjective A N)

/-- Nilpotence of the base residue kernel and augmentation kernel yields the
explicit product bound. Neither exponent is specialized to two. -/
theorem residue_kernel_pow_eq_bot (ρ : A →+* k) (n m : ℕ)
    (hbase : (RingHom.ker ρ) ^ n = ⊥)
    (hnil : (RingHom.ker (augmentation A N)) ^ m = ⊥) :
    (RingHom.ker (residue A N ρ)) ^ (n * m) = ⊥ := by
  have hstep : (RingHom.ker (residue A N ρ)) ^ n ≤
      RingHom.ker (augmentation A N) := by
    change (RingHom.ker (ρ.comp (augmentation A N))) ^ n ≤ _
    rw [← RingHom.comap_ker]
    have h := Ideal.le_comap_pow (augmentation A N) (K := RingHom.ker ρ) n
    rw [hbase] at h
    exact h
  apply le_antisymm _ bot_le
  rw [pow_mul]
  exact (pow_le_pow_left' hstep m).trans (le_of_eq hnil)

end VasiuNilpotentSplitTest
