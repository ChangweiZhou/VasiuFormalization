import RequestProject.Vasiu.NativeCyclicMiddleMatrixSpanComparisonGroupIso
import RequestProject.Vasiu.MiddleMatrixKernelCoefficientSpanReduction

/-! Actual native group comparison from equal first-column residues modulo
the SECOND degree d. Finite subgroup equality is produced internally.
No agreement of ordered higher/full-three markings is claimed. -/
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

def cyclicMiddleMatrixColumnComparisonGroupIso
    (h0 : ZMod.castHom (middleMatrixDegree_dvd d N) (ZMod d) (C.val 0 0) =
      ZMod.castHom (middleMatrixDegree_dvd d N) (ZMod d) (C'.val 0 0))
    (h1 : ZMod.castHom (middleMatrixDegree_dvd d N) (ZMod d) (C.val 1 0) =
      ZMod.castHom (middleMatrixDegree_dvd d N) (ZMod d) (C'.val 1 0)) :
    Grp.mk (H).overObj ≅ Grp.mk (K).overObj :=
  cyclicMiddleMatrixSpanComparisonGroupIso R0 W e d N he hd hu A B hb C C'
    (middleMatrixKernelCoefficientSpan_eq_of_firstColumn_reduction e d N C.val C'.val h0 h1)

theorem cyclicMiddleMatrixColumnComparisonGroupIso_projection
    (h0 : ZMod.castHom (middleMatrixDegree_dvd d N) (ZMod d) (C.val 0 0) =
      ZMod.castHom (middleMatrixDegree_dvd d N) (ZMod d) (C'.val 0 0))
    (h1 : ZMod.castHom (middleMatrixDegree_dvd d N) (ZMod d) (C.val 1 0) =
      ZMod.castHom (middleMatrixDegree_dvd d N) (ZMod d) (C'.val 1 0)) :
    (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left ≫
      (cyclicMiddleMatrixColumnComparisonGroupIso R0 W e d N he hd hu A B hb C C' h0 h1).hom.hom.hom.left =
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C').left := by
  unfold cyclicMiddleMatrixColumnComparisonGroupIso
  rw [cyclicMiddleMatrixSpanComparisonGroupIso_hom_left]
  exact cyclicMiddleMatrixSpanComparisonIso_projection R0 W e d N he hd hu A B hb C C' _

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixColumnComparisonGroupIso
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixColumnComparisonGroupIso_projection
