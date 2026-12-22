import RequestProject.Vasiu.OriginalMarkedFamilyMatrixLaws
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Chosen classifiers and arbitrary projected sections respect actual
same-carrier matrix product re-marking, including an explicit product equality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
variable (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]
  (M : OriginalMarkedFamily T) (A B C : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))

theorem classifier_matrix_mul_eq (h : A*B=C) :
    classifierAlgHom R ((M.matrix A).matrix B) = classifierAlgHom R (M.matrix C) := by
  subst C
  exact (classifierAlgHom_eq_iff R ((M.matrix A).matrix B) (M.matrix (A*B))).2
    ⟨matrixMulIso M A B, matrixMulIso_marked M A B⟩

theorem classifierProjected_matrix_mul_eq (h : A*B=C)
    (U V : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) M.family.hom) (hUV : U=V) :
    (classifierProjectedSection R ((M.matrix A).matrix B) U).val =
      (classifierProjectedSection R (M.matrix C) V).val := by
  subst C
  subst V
  exact classifierProjectedSection_markedIso R ((M.matrix A).matrix B) (M.matrix (A*B))
    (matrixMulIso M A B) (matrixMulIso_marked M A B) U U (Category.comp_id _)

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifier_matrix_mul_eq
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjected_matrix_mul_eq
