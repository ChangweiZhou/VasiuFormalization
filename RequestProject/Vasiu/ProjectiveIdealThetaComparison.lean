import RequestProject.Vasiu.OrderedLaurentImageThetaComparison
import RequestProject.Vasiu.ProjectiveIdealCompletedShortExactComplex
import RequestProject.Vasiu.ProjectiveIdealCohomologyCompletionComparison

/-! Canonical completion comparison for the ORIGINAL ideal quotient,
conditional only on the explicitly stated canonical FREE theta comparison.
The presentation and its completed short exact row are produced from the
original ideal, and the kernel/image comparisons use bounded syzygies. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)
variable (hfree : ∀ (ι : Type) [Fintype ι] (d : ι → ℤ) (n : ℤ) (q : ℕ),
  IsIso (HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R a
    (orderedLaurentShiftedCochainComplex R N d n)) q))

include hfree

theorem projectiveIdealQuotient_theta_isIso (q : ℕ) :
    IsIso (HomologicalComplex.homologyMap (coefficientTensorToCompletedCochain R a
      (projectiveIdealQuotientCechComplex N R I)) q) := by
  obtain ⟨m,d,F,hF,himage,hSc⟩ :=
    projectiveIdeal_exists_completed_shortExact_initial_complex N R I a
  let S := projectiveIdealInitialShortComplex N R I m d F hF himage
  have hS := projectiveIdealInitialShortComplex_shortExact N R I m d F hF himage
  have hleft (k : ℕ) : IsIso (HomologicalComplex.homologyMap
      (coefficientTensorCompletionRowMap R a S).τ₁ k) :=
    orderedLaurentImage_theta_isIso R N a hfree (fun j => (d j : ℤ)) (fun _ : Unit => 0)
      (polynomialFiniteAugmentationMatrix R N m F)
      (polynomialFiniteAugmentationMatrix_homogeneous R N m (fun j => (d j : ℤ)) F
        (fun j => hF j)) 0 k
  letI := hleft q
  letI : IsIso (HomologicalComplex.homologyMap
      (coefficientTensorCompletionRowMap R a S).τ₂ q) := hfree Unit (fun _ => 0) 0 q
  apply HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃
    (coefficientTensorCompletionRowMap R a S)
    (coefficientTensorCompletion_cochain_shortExact R a S hS) hSc q inferInstance inferInstance
  · intro j hj
    change q+1 = j at hj
    subst j
    exact hleft (q+1)
  · intro j hj
    change q+1 = j at hj
    subst j
    letI : IsIso (HomologicalComplex.homologyMap
        (coefficientTensorCompletionRowMap R a S).τ₂ (q+1)) :=
      hfree Unit (fun _ => 0) 0 (q+1)
    infer_instance

theorem projectiveIdealCohomologyCompletionComparison_bijective_of_free
    (hN : 0 < N) (q : ℕ) :
    Function.Bijective (projectiveIdealCohomologyCompletionComparison N R I a hN q) := by
  rw [projectiveIdealCohomologyCompletionComparison_bijective_iff]
  letI := projectiveIdealQuotient_theta_isIso N R I a hfree q
  exact ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
    (ModuleCat.epi_iff_surjective _).mp inferInstance⟩

end VasiuICM
#print axioms VasiuICM.projectiveIdealQuotient_theta_isIso
#print axioms VasiuICM.projectiveIdealCohomologyCompletionComparison_bijective_of_free
