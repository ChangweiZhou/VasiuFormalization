import RequestProject.Vasiu.NativeCyclicMiddleMatrixVaryingSpanComparison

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
def cyclicMiddleMatrixVaryingSpanComparisonIso :
    (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.carrier ≅
    (cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu2 A B hb2 C').family.carrier :=
  Classical.choose (cyclicMiddleMatrixVaryingSpan_exists_comparison R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan)

theorem cyclicMiddleMatrixVaryingSpanComparisonIso_projection :
    (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left ≫
      (cyclicMiddleMatrixVaryingSpanComparisonIso R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan).hom = (q2).left :=
  (Classical.choose_spec (cyclicMiddleMatrixVaryingSpan_exists_comparison R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan)).1

theorem cyclicMiddleMatrixVaryingSpanComparisonIso_inv_projection :
    (q2).left ≫ (cyclicMiddleMatrixVaryingSpanComparisonIso R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan).inv =
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left :=
  (Classical.choose_spec (cyclicMiddleMatrixVaryingSpan_exists_comparison R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan)).2

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixVaryingSpanComparisonIso_projection
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixVaryingSpanComparisonIso_inv_projection
