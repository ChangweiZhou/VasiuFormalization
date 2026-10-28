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

def projectiveIdealCohomologyCompletionComparison (hN : 0 < N) (q : ℕ) :
    AdicCompletion a ((projectiveIdealQuotientCechComplex N R I).homology q) →ₗ[AdicCompletion a R]
      (coefficientCompletedCochainComplex R a (projectiveIdealQuotientCechComplex N R I)).homology q :=
  (HomologicalComplex.homologyMap
    (coefficientTensorToCompletedCochain R a (projectiveIdealQuotientCechComplex N R I)) q).hom.comp
      (projectiveIdealCompletedCohomologyTensorEquiv N R I a hN q).toLinearMap

theorem projectiveIdealCohomologyCompletionComparison_bijective_iff
    (hN : 0 < N) (q : ℕ) :
    Function.Bijective (projectiveIdealCohomologyCompletionComparison N R I a hN q) ↔
      Function.Bijective (HomologicalComplex.homologyMap
        (coefficientTensorToCompletedCochain R a (projectiveIdealQuotientCechComplex N R I)) q).hom :=
  Function.Bijective.of_comp_iff _
    (projectiveIdealCompletedCohomologyTensorEquiv N R I a hN q).bijective

theorem projectiveIdealCohomologyCompletionComparison_of
    (hN : 0 < N) (q : ℕ)
    (x : (projectiveIdealQuotientCechComplex N R I).homology q) :
    projectiveIdealCohomologyCompletionComparison N R I a hN q
      (AdicCompletion.of a ((projectiveIdealQuotientCechComplex N R I).homology q) x) =
      (HomologicalComplex.homologyMap
        (coefficientTensorToCompletedCochain R a (projectiveIdealQuotientCechComplex N R I)) q).hom
        ((coefficientTensorCompletionHomologyIso R a
          (projectiveIdealQuotientCechComplex N R I) q).inv (1 ⊗ₜ[R] x)) := by
  letI : Module.Finite R ((projectiveIdealQuotientCechComplex N R I).homology q) :=
    projectiveIdealQuotientCechHomology_finite N R I hN q
  change (HomologicalComplex.homologyMap
    (coefficientTensorToCompletedCochain R a (projectiveIdealQuotientCechComplex N R I)) q).hom
    ((coefficientTensorCompletionHomologyIso R a
    (projectiveIdealQuotientCechComplex N R I) q).inv
      ((AdicCompletion.ofTensorProductEquivOfFiniteNoetherian a
        ((projectiveIdealQuotientCechComplex N R I).homology q)).symm
          (AdicCompletion.of a ((projectiveIdealQuotientCechComplex N R I).homology q) x))) = _
  rw [AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_symm_of]

end VasiuICM
#print axioms VasiuICM.projectiveIdealCohomologyCompletionComparison
#print axioms VasiuICM.projectiveIdealCohomologyCompletionComparison_bijective_iff
#print axioms VasiuICM.projectiveIdealCohomologyCompletionComparison_of
