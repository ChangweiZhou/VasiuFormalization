import RequestProject.Vasiu.CoefficientTensorCompletionExact
import RequestProject.Vasiu.ProjectiveIdealQuotientHomologyFinite

/-! The canonical cohomology-completion comparison for the ORIGINAL
projective ideal quotient complex. The map is defined, NOT asserted invertible.
Its bijectivity is precisely that of homology of the canonical tensor-to-
completion map. Only cohomology, not Laurent terms, is assumed/proved finite. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

def projectiveIdealCompletedCohomologyTensorEquiv (hN : 0 < N) (q : ℕ) :
    AdicCompletion a ((projectiveIdealQuotientCechComplex N R I).homology q) ≃ₗ[AdicCompletion a R]
      (((coefficientTensorCompletionFunctor R a).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (projectiveIdealQuotientCechComplex N R I)).homology q := by
  letI : Module.Finite R ((projectiveIdealQuotientCechComplex N R I).homology q) :=
    projectiveIdealQuotientCechHomology_finite N R I hN q
  exact (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian a
    ((projectiveIdealQuotientCechComplex N R I).homology q)).symm.trans
      (coefficientTensorCompletionHomologyIso R a (projectiveIdealQuotientCechComplex N R I) q).symm.toLinearEquiv

/-- Degree-`q` cohomology of a cochain complex over the completed ring. This is
`C.homology q` itself (a reducible name).

Dec 2 Mathlib: the kernel ran out of time and memory checking `.homology q` written
directly on the concrete completed Čech complex below; the same object reached through
this name for an arbitrary complex checks at once. -/
abbrev completedComplexHomology (C : CochainComplex (ModuleCat.{u} (AdicCompletion a R)) ℕ)
    (q : ℕ) : ModuleCat.{u} (AdicCompletion a R) :=
  C.homology q

/-- The cohomology map of the tensor-to-completion cochain map, landing in
`completedComplexHomology`; it is `(HomologicalComplex.homologyMap _ q).hom`. -/
def tensorToCompletedHomologyMap (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) :
    (((coefficientTensorCompletionFunctor R a).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj C).homology q →ₗ[AdicCompletion a R]
      completedComplexHomology R a (coefficientCompletedCochainComplex R a C) q :=
  (HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R a C) q).hom

/-- The tensor-to-completion comparison on cohomology, for an arbitrary complex `C`,
after an identification `e` of the tensor side. -/
def cohomologyCompletionComparisonOf (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ)
    (e : AdicCompletion a (C.homology q) ≃ₗ[AdicCompletion a R]
      (((coefficientTensorCompletionFunctor R a).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj C).homology q) :
    AdicCompletion a (C.homology q) →ₗ[AdicCompletion a R]
      completedComplexHomology R a (coefficientCompletedCochainComplex R a C) q :=
  (tensorToCompletedHomologyMap R a C q).comp e.toLinearMap

def projectiveIdealCohomologyCompletionComparison (hN : 0 < N) (q : ℕ) :
    AdicCompletion a ((projectiveIdealQuotientCechComplex N R I).homology q) →ₗ[AdicCompletion a R]
      completedComplexHomology R a
        (coefficientCompletedCochainComplex R a (projectiveIdealQuotientCechComplex N R I)) q :=
  cohomologyCompletionComparisonOf R a (projectiveIdealQuotientCechComplex N R I) q
    (projectiveIdealCompletedCohomologyTensorEquiv N R I a hN q)

theorem cohomologyCompletionComparisonOf_bijective_iff (C : CochainComplex (ModuleCat.{u} R) ℕ)
    (q : ℕ) (e : AdicCompletion a (C.homology q) ≃ₗ[AdicCompletion a R]
      (((coefficientTensorCompletionFunctor R a).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj C).homology q) :
    Function.Bijective (cohomologyCompletionComparisonOf R a C q e) ↔
      Function.Bijective
        (HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R a C) q).hom :=
  Function.Bijective.of_comp_iff _ e.bijective

theorem cohomologyCompletionComparisonOf_apply (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ)
    (e : AdicCompletion a (C.homology q) ≃ₗ[AdicCompletion a R]
      (((coefficientTensorCompletionFunctor R a).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj C).homology q)
    (y : AdicCompletion a (C.homology q)) :
    cohomologyCompletionComparisonOf R a C q e y = tensorToCompletedHomologyMap R a C q (e y) :=
  rfl

theorem projectiveIdealCohomologyCompletionComparison_bijective_iff
    (hN : 0 < N) (q : ℕ) :
    Function.Bijective (projectiveIdealCohomologyCompletionComparison N R I a hN q) ↔
      Function.Bijective (HomologicalComplex.homologyMap
        (coefficientTensorToCompletedCochain R a (projectiveIdealQuotientCechComplex N R I)) q).hom :=
  cohomologyCompletionComparisonOf_bijective_iff R a _ q
    (projectiveIdealCompletedCohomologyTensorEquiv N R I a hN q)

theorem projectiveIdealCohomologyCompletionComparison_of
    (hN : 0 < N) (q : ℕ)
    (x : (projectiveIdealQuotientCechComplex N R I).homology q) :
    projectiveIdealCohomologyCompletionComparison N R I a hN q
      (AdicCompletion.of a ((projectiveIdealQuotientCechComplex N R I).homology q) x) =
      tensorToCompletedHomologyMap R a (projectiveIdealQuotientCechComplex N R I) q
        ((coefficientTensorCompletionHomologyIso R a
          (projectiveIdealQuotientCechComplex N R I) q).inv (1 ⊗ₜ[R] x)) := by
  have he : projectiveIdealCompletedCohomologyTensorEquiv N R I a hN q
      (AdicCompletion.of a ((projectiveIdealQuotientCechComplex N R I).homology q) x) =
      (coefficientTensorCompletionHomologyIso R a
        (projectiveIdealQuotientCechComplex N R I) q).inv (1 ⊗ₜ[R] x) := by
    letI : Module.Finite R ((projectiveIdealQuotientCechComplex N R I).homology q) :=
      projectiveIdealQuotientCechHomology_finite N R I hN q
    change (coefficientTensorCompletionHomologyIso R a
      (projectiveIdealQuotientCechComplex N R I) q).inv
        ((AdicCompletion.ofTensorProductEquivOfFiniteNoetherian a
          ((projectiveIdealQuotientCechComplex N R I).homology q)).symm
            (AdicCompletion.of a ((projectiveIdealQuotientCechComplex N R I).homology q) x)) = _
    rw [AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_symm_of]
  exact (cohomologyCompletionComparisonOf_apply R a _ q _ _).trans (congrArg _ he)

end VasiuICM
#print axioms VasiuICM.projectiveIdealCohomologyCompletionComparison
#print axioms VasiuICM.projectiveIdealCohomologyCompletionComparison_bijective_iff
#print axioms VasiuICM.projectiveIdealCohomologyCompletionComparison_of
