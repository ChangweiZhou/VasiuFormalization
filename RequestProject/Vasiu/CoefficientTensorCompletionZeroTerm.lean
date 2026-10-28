import RequestProject.Vasiu.CoefficientTensorCompletionExact

/-! Above the actual Cech term bound both native homologies vanish. This
uses the original term being zero and zero-preservation of both functors,
not finiteness or exactness of completion. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R)

theorem coefficientTensorCompletion_homologyMap_isIso_of_zero_term
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) (hzero : IsZero (C.X q)) :
    IsIso (HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I C) q) := by
  let T := ((coefficientTensorCompletionFunctor R I).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj C
  let K := coefficientCompletedCochainComplex R I C
  have hT : IsZero ((T.sc q).X₂) :=
    (coefficientTensorCompletionFunctor R I).map_isZero hzero
  have hK : IsZero ((K.sc q).X₂) :=
    (coefficientCompletionFunctor R I).map_isZero hzero
  have hzT : IsZero (T.homology q) :=
    ((T.sc q).exact_iff_isZero_homology).mp ((T.sc q).exact_of_isZero_X₂ hT)
  have hzK : IsZero (K.homology q) :=
    ((K.sc q).exact_iff_isZero_homology).mp ((K.sc q).exact_of_isZero_X₂ hK)
  have heq : HomologicalComplex.homologyMap
      (coefficientTensorToCompletedCochain R I C) q = (hzT.iso hzK).hom :=
    hzT.eq_of_src _ _
  rw [heq]
  infer_instance

end VasiuICM
#print axioms VasiuICM.coefficientTensorCompletion_homologyMap_isIso_of_zero_term
