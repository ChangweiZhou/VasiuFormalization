import RequestProject.Vasiu.NativeCyclicMiddleMatrixSpanComparisonIso
import RequestProject.Vasiu.NativeCyclicMiddleMatrixCompositeGeometry
import RequestProject.Vasiu.NativeEtaleQuotientComparisonGroupIso

/-! Equal explicit finite source subgroups compare the EXISTING native
quotient groups over the original base. No ordered-marking identification
is inferred from kernel equality. -/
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
local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family
  (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C))
local notation "K" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family
  (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C'))
local notation "q" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C
local notation "r" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C'

 theorem cyclicMiddleMatrixSpanComparisonIso_over
    (hCC : middleMatrixKernelCoefficientSpan e d N C.val = middleMatrixKernelCoefficientSpan e d N C'.val) :
    (cyclicMiddleMatrixSpanComparisonIso R0 W e d N he hd hu A B hb C C' hCC).hom ≫ (K).hom = (H).hom := by
  have hq := cyclicMiddleMatrixCompositeHom_finiteEtale_surjective R0 W e d N he hd hu A B hb C
  letI : Etale (q).left := hq.2.1
  letI : Surjective (q).left := hq.2.2
  exact (projectiveCommGroupScheme W).etaleQuotientComparison_over (H) (K) q r
    (cyclicMiddleMatrixSpanComparisonIso R0 W e d N he hd hu A B hb C C' hCC)
    (cyclicMiddleMatrixSpanComparisonIso_projection R0 W e d N he hd hu A B hb C C' hCC)

 def cyclicMiddleMatrixSpanComparisonGroupIso
    (hCC : middleMatrixKernelCoefficientSpan e d N C.val = middleMatrixKernelCoefficientSpan e d N C'.val) :
    Grp.mk (H).overObj ≅ Grp.mk (K).overObj := by
  have hq := cyclicMiddleMatrixCompositeHom_finiteEtale_surjective R0 W e d N he hd hu A B hb C
  letI : Etale (q).left := hq.2.1
  letI : Surjective (q).left := hq.2.2
  exact (projectiveCommGroupScheme W).etaleQuotientComparisonGroupIso (H) (K) q r
    (cyclicMiddleMatrixSpanComparisonIso R0 W e d N he hd hu A B hb C C' hCC)
    (cyclicMiddleMatrixSpanComparisonIso_projection R0 W e d N he hd hu A B hb C C' hCC)

 theorem cyclicMiddleMatrixSpanComparisonGroupIso_hom_left
    (hCC : middleMatrixKernelCoefficientSpan e d N C.val = middleMatrixKernelCoefficientSpan e d N C'.val) :
    (cyclicMiddleMatrixSpanComparisonGroupIso R0 W e d N he hd hu A B hb C C' hCC).hom.hom.hom.left =
      (cyclicMiddleMatrixSpanComparisonIso R0 W e d N he hd hu A B hb C C' hCC).hom := rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSpanComparisonIso_over
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSpanComparisonGroupIso
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSpanComparisonGroupIso_hom_left
