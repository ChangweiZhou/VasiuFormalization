import RequestProject.Vasiu.OriginalMarkedFamilyMatrixLaws
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual chosen classifier and arbitrary section projection under a
trivial full-three matrix re-marking. The identity comparison is geometric. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
variable (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]
  (M : OriginalMarkedFamily T) (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))

theorem classifier_matrix_one (hA : A=1) :
    classifierAlgHom R (M.matrix A) = classifierAlgHom R M := by
  subst A
  exact (classifierAlgHom_eq_iff R (M.matrix 1) M).2 ⟨matrixOneIso M, matrixOneIso_marked M⟩

theorem classifierProjected_matrix_one (hA : A=1)
    (U : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) M.family.hom) :
    (classifierProjectedSection R (M.matrix A) U).val = (classifierProjectedSection R M U).val := by
  subst A
  exact classifierProjectedSection_markedIso R (M.matrix 1) M
    (matrixOneIso M) (matrixOneIso_marked M) U U (Category.comp_id _)

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifier_matrix_one
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjected_matrix_one
