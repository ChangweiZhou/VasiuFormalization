import RequestProject.Vasiu.NativeCyclicMiddleMatrixVaryingSpanComparisonIso
import RequestProject.Vasiu.NativeCyclicMiddleMatrixCompositeGeometry
import RequestProject.Vasiu.NativeEtaleQuotientComparisonGroupIso

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d e' d' N : ℕ) [NeZero e] [NeZero d] [NeZero e'] [NeZero d'] [NeZero N]
variable (he : 2 ≤ e) (hd : 2 ≤ d) (he' : 2 ≤ e') (hd' : 2 ≤ d')
variable (h : e*d = e'*d') (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
variable (C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d'*N))))
local notation "hu2" => cyclicMiddleMatrix_equalProduct_unit
  (e:=e) (d:=d) (e':=e') (d':=d') (N:=N) (h:=h) (hu:=hu)
local notation "hb2" => cyclicMiddleMatrix_equalProduct_basis
  (W:=W) (e:=e) (d:=d) (e':=e') (d':=d') (N:=N) (h:=h) (A:=A) (B:=B) (hb:=hb)
local notation "q2" => cyclicMiddleMatrixCompositeHom R0 W e' d' N he' hd' hu2 A B hb2 C'

variable (hspan : (middleMatrixKernelCoefficientSpan e d N C.val).map
  (equalModulusCoefficientMap (cyclicMiddleMatrix_level_eq h).symm) =
    middleMatrixKernelCoefficientSpan e' d' N C'.val)
local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family
  (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C))
local notation "K" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family
  (cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu2 A B hb2 C'))
local notation "q" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C

theorem cyclicMiddleMatrixVaryingSpanComparisonIso_over :
    (cyclicMiddleMatrixVaryingSpanComparisonIso R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan).hom ≫ (K).hom = (H).hom := by
  have hq := cyclicMiddleMatrixCompositeHom_finiteEtale_surjective R0 W e d N he hd hu A B hb C
  letI : Etale (q).left := hq.2.1
  letI : Surjective (q).left := hq.2.2
  exact (projectiveCommGroupScheme W).etaleQuotientComparison_over (H) (K) q q2
    (cyclicMiddleMatrixVaryingSpanComparisonIso R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan)
    (cyclicMiddleMatrixVaryingSpanComparisonIso_projection R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan)

def cyclicMiddleMatrixVaryingSpanComparisonGroupIso :
    Grp.mk (H).overObj ≅ Grp.mk (K).overObj := by
  have hq := cyclicMiddleMatrixCompositeHom_finiteEtale_surjective R0 W e d N he hd hu A B hb C
  letI : Etale (q).left := hq.2.1
  letI : Surjective (q).left := hq.2.2
  exact (projectiveCommGroupScheme W).etaleQuotientComparisonGroupIso (H) (K) q q2
    (cyclicMiddleMatrixVaryingSpanComparisonIso R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan)
    (cyclicMiddleMatrixVaryingSpanComparisonIso_projection R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan)

theorem cyclicMiddleMatrixVaryingSpanComparisonGroupIso_hom_left :
    (cyclicMiddleMatrixVaryingSpanComparisonGroupIso R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan).hom.hom.hom.left =
      (cyclicMiddleMatrixVaryingSpanComparisonIso R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan).hom := rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixVaryingSpanComparisonIso_over
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixVaryingSpanComparisonGroupIso
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixVaryingSpanComparisonGroupIso_hom_left
