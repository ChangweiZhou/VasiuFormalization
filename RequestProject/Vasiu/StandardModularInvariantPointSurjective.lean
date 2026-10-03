import RequestProject.Vasiu.StandardModularInvariantPointFibres
import RequestProject.Vasiu.StandardModularIntegralDeckTorsor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Actual lifting of fixed-algebra complex points

For a given point of the actual fixed algebra, base change of the checked
finite faithfully-flat cover gives a nonzero finite complex algebra. A maximal
quotient embeds into the algebraically closed field C. Its composite with the
actual tensor-product inclusion lifts the original point, with the restriction
identity proved from the structure maps. Surjectivity is a conclusion.
-/

noncomputable section
namespace VasiuICM.StandardModularInvariantPointFibres

open scoped TensorProduct
open StandardModularIntegralLevelThree StandardModularIntegralAdjointQuotient
open StandardModularIntegralDeckQuotient

attribute [local instance] StandardModularIntegralDeckQuotient.affineSelfDistribMulAction
attribute [local instance] StandardModularIntegralAdjointQuotient.affineSelfModule

private theorem finite_complex_algebra_point (D : Type) [CommRing D]
    [Algebra ℂ D] [Module.Finite ℂ D] [Nontrivial D] :
    Nonempty (D →ₐ[ℂ] ℂ) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal D
  letI : m.IsMaximal := hm
  letI : Field (D ⧸ m) := Ideal.Quotient.field m
  letI : Module.Finite ℂ (D ⧸ m) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℂ m).toLinearMap
      (Ideal.Quotient.mk_surjective)
  letI : Algebra.IsIntegral ℂ (D ⧸ m) := Algebra.IsIntegral.of_finite _ _
  letI : Algebra.IsAlgebraic ℂ (D ⧸ m) := inferInstance
  let f : (D ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  exact ⟨f.comp (Ideal.Quotient.mkₐ ℂ m)⟩

private theorem lift_point_of_finite_faithfullyFlat
    (A B : Type) [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    [Algebra A B] [IsScalarTower ℚ A B]
    [Module.Finite A B] [Module.FaithfullyFlat A B] (psi : A →ₐ[ℚ] ℂ) :
    ∃ phi : B →ₐ[ℚ] ℂ, phi.comp (IsScalarTower.toAlgHom ℚ A B) = psi := by
  letI : Algebra A ℂ := psi.toRingHom.toAlgebra
  letI : IsScalarTower ℚ A ℂ := IsScalarTower.of_algHom psi
  let D := ℂ ⊗[A] B
  letI : Nontrivial D := Module.FaithfullyFlat.rTensor_nontrivial A B ℂ
  letI : Module.Finite ℂ D := Module.Finite.base_change A ℂ B
  obtain ⟨g⟩ := finite_complex_algebra_point D
  let i : B →ₐ[A] D := Algebra.TensorProduct.includeRight
  let phi : B →ₐ[ℚ] ℂ := (g.restrictScalars ℚ).comp (i.restrictScalars ℚ)
  refine ⟨phi, ?_⟩
  apply AlgHom.ext
  intro a
  change g (i (algebraMap A B a)) = psi a
  rw [i.commutes]
  change g (algebraMap ℂ D (psi a)) = psi a
  exact g.commutes (psi a)

private theorem fixed_faithfullyFlat :
    Module.FaithfullyFlat (adjointSubalgebra ℚ) (CoordinateRing ℚ) := by
  letI : Nontrivial (CoordinateRing ℚ) :=
    StandardModularFineLevelThreeScheme.coordinateRing_nontrivial
  have h2 : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have h := deckFaithfullyFlat ℚ h2
  rw [invariantSubalgebra_eq_adjoint ℚ] at h
  exact h

/-- Every actual complex point of the fixed algebra lifts to an actual point
of the coordinate ring. The finite faithfully-flat quotient supplies the lift. -/
theorem restrictToFixed_surjective : Function.Surjective restrictToFixed := by
  intro psi
  have h2 : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  letI : Module.Finite (adjointSubalgebra ℚ) (CoordinateRing ℚ) :=
    StandardModularIntegralAdjointQuotient.moduleFinite ℚ h2
  letI : Module.FaithfullyFlat (adjointSubalgebra ℚ) (CoordinateRing ℚ) :=
    fixed_faithfullyFlat
  obtain ⟨phi, hphi⟩ := lift_point_of_finite_faithfullyFlat
    (adjointSubalgebra ℚ) (CoordinateRing ℚ) psi
  exact ⟨phi, hphi⟩

end VasiuICM.StandardModularInvariantPointFibres

#print axioms VasiuICM.StandardModularInvariantPointFibres.restrictToFixed_surjective
