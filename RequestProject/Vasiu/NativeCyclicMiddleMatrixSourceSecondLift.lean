import RequestProject.Vasiu.NativeCyclicMiddleMatrixSourceLift
import RequestProject.Vasiu.NativeCyclicWeightedMatrixImageRelation

/-! The arbitrary middle second column has an explicit lift on the ORIGINAL curve:
matrixSecond(A,[e]B,C). No lift or kernel equality is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

def cyclicMiddleMatrixSourceSecondLift : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
    (projectiveCommGroupScheme W).hom :=
  (projectiveCommGroupScheme W).matrixSecondSection (𝟙 _) A
    ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) e B) C.val

theorem cyclicMiddleMatrixSourceSecondLift_image :
    (projectiveCommGroupScheme W).cyclicImageFirst
      (nativeCyclicHigherMarkedFamily W e (d*N) he hu A B hb).family.toCommGroupSchemeOver
      (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb)
      (cyclicMiddleMatrixSourceSecondLift W e d N A B C) =
        cyclicMiddleMatrixSecond W e d N he hu A B hb C := by
  unfold cyclicMiddleMatrixSourceSecondLift cyclicMiddleMatrixSecond
  rw [CommGroupSchemeOver.cyclicImageFirst_matrixSecondSection,
    ← CommGroupSchemeOver.cyclicDegreeImageSecond_eq_first_nsmul]
  rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceSecondLift_image
