import RequestProject.Vasiu.NativeCyclicMiddleMatrixSpanComparison

/-! Chosen actual projection-preserving scheme comparison for equal finite
coefficient subgroups, with both projection laws. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

def cyclicMiddleMatrixSpanComparisonIso
    (hCC : middleMatrixKernelCoefficientSpan e d N C.val = middleMatrixKernelCoefficientSpan e d N C'.val) :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.carrier ≅
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C').family.carrier :=
  Classical.choose (cyclicMiddleMatrix_exists_comparison_of_span_eq R0 W e d N he hd hu A B hb C C' hCC)

variable (hCC : middleMatrixKernelCoefficientSpan e d N C.val = middleMatrixKernelCoefficientSpan e d N C'.val)

theorem cyclicMiddleMatrixSpanComparisonIso_projection :
    (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left ≫
      (cyclicMiddleMatrixSpanComparisonIso R0 W e d N he hd hu A B hb C C' hCC).hom =
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C').left :=
  (Classical.choose_spec (cyclicMiddleMatrix_exists_comparison_of_span_eq R0 W e d N he hd hu A B hb C C' hCC)).1

theorem cyclicMiddleMatrixSpanComparisonIso_inv_projection :
    (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C').left ≫
      (cyclicMiddleMatrixSpanComparisonIso R0 W e d N he hd hu A B hb C C' hCC).inv =
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left :=
  (Classical.choose_spec (cyclicMiddleMatrix_exists_comparison_of_span_eq R0 W e d N he hd hu A B hb C C' hCC)).2

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSpanComparisonIso_projection
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSpanComparisonIso_inv_projection
