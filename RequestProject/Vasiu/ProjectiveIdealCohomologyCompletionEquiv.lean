import RequestProject.Vasiu.ProjectiveFormalFreeThetaAllDegrees
import RequestProject.Vasiu.OrderedLaurentShiftedThetaComparison
import RequestProject.Vasiu.ProjectiveIdealThetaComparison

/-! The canonical adic cohomology comparison for the ORIGINAL projective
ideal quotient complex is an equivalence. All free comparisons and bounded
syzygy inputs are produced: no hfree premise, completed-row premise, or finite
Laurent-term assumption remains. These are the native ordered quotient-Cech
homology groups; a separate geometric Gamma/formal-section identification
is needed at degree zero, and no higher derived-sheaf comparison is asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

theorem projectiveIdealQuotient_theta_isIso_of_noetherian (hN : 0 < N) (q : ℕ) :
    IsIso (HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R a
      (projectiveIdealQuotientCechComplex N R I)) q) := by
  apply projectiveIdealQuotient_theta_isIso N R I a
  intro J _ d n k
  exact orderedLaurentShifted_theta_isIso_of_weights R N a
    (fun w j => orderedLaurentTheta_homologyMap_isIso R N w a hN j) J d n k

theorem projectiveIdealCohomologyCompletionComparison_bijective
    (hN : 0 < N) (q : ℕ) :
    Function.Bijective (projectiveIdealCohomologyCompletionComparison N R I a hN q) := by
  rw [projectiveIdealCohomologyCompletionComparison_bijective_iff]
  letI := projectiveIdealQuotient_theta_isIso_of_noetherian N R I a hN q
  exact ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
    (ModuleCat.epi_iff_surjective _).mp inferInstance⟩

def projectiveIdealCohomologyCompletionEquiv (hN : 0 < N) (q : ℕ) :
    AdicCompletion a ((projectiveIdealQuotientCechComplex N R I).homology q) ≃ₗ[AdicCompletion a R]
      completedComplexHomology R a
        (coefficientCompletedCochainComplex R a (projectiveIdealQuotientCechComplex N R I)) q :=
  LinearEquiv.ofBijective (projectiveIdealCohomologyCompletionComparison N R I a hN q)
    (projectiveIdealCohomologyCompletionComparison_bijective N R I a hN q)

@[simp] theorem projectiveIdealCohomologyCompletionEquiv_apply
    (hN : 0 < N) (q : ℕ)
    (x : AdicCompletion a ((projectiveIdealQuotientCechComplex N R I).homology q)) :
    projectiveIdealCohomologyCompletionEquiv N R I a hN q x =
      projectiveIdealCohomologyCompletionComparison N R I a hN q x := rfl

end VasiuICM
#print axioms VasiuICM.projectiveIdealQuotient_theta_isIso_of_noetherian
#print axioms VasiuICM.projectiveIdealCohomologyCompletionComparison_bijective
#print axioms VasiuICM.projectiveIdealCohomologyCompletionEquiv
