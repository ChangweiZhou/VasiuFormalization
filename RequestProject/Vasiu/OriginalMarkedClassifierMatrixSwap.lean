import RequestProject.Vasiu.OriginalMarkedFamilyMatrixSwap
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Chosen-classifier compatibility for the actual unsigned-swap marking
comparison. The carrier and every arbitrary section remain the same. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
variable (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]
  (M : OriginalMarkedFamily T) (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))

theorem classifier_matrix_swap (hA : A = unsignedSwapMatrixUnit (ZMod 3)) :
    classifierAlgHom R (M.matrix A) = classifierAlgHom R M.swap := by
  subst A
  exact (classifierAlgHom_eq_iff R (M.matrix (unsignedSwapMatrixUnit (ZMod 3))) M.swap).2
    ⟨matrixSwapIso M, matrixSwapIso_marked M⟩

theorem classifierProjected_matrix_swap (hA : A = unsignedSwapMatrixUnit (ZMod 3))
    (U V : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) M.family.hom) (hUV : U=V) :
    (classifierProjectedSection R (M.matrix A) U).val = (classifierProjectedSection R M.swap V).val := by
  subst A
  subst V
  exact classifierProjectedSection_markedIso R (M.matrix (unsignedSwapMatrixUnit (ZMod 3))) M.swap
    (matrixSwapIso M) (matrixSwapIso_marked M) U U (Category.comp_id _)

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifier_matrix_swap
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjected_matrix_swap
