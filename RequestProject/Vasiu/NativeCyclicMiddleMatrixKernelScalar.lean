import RequestProject.Vasiu.NativeCyclicMiddleMatrixSourceLift
import RequestProject.Vasiu.OriginalMarkedClassifierNativeMultiples

/-! The actual normalized second cyclic kernel generator is the image of
[3]([N]matrixFirst(A,[e]B,C)) on the original curve. Both the middle
classifier and this lift are produced from original data. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

def cyclicMiddleMatrixSourceKernel : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
    (projectiveCommGroupScheme W).hom :=
  (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
    ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
      (cyclicMiddleMatrixSourceLift W e d N A B C))

theorem cyclicMiddleMatrixNativeFirst_kernel :
    (projectiveCommGroupScheme (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) 3
      ((projectiveCommGroupScheme (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C)).toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) N (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C)) =
    classifierNativeSection R0 (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C)
      ((projectiveCommGroupScheme W).cyclicImageFirst
        (nativeCyclicHigherMarkedFamily W e (d*N) he hu A B hb).family.toCommGroupSchemeOver
        (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb)
        (cyclicMiddleMatrixSourceKernel W e d N A B C)) := by
  let M := cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C
  let P := cyclicMiddleMatrixFirst W e d N he hu A B hb C
  change (projectiveCommGroupScheme (classifierNativeCurve R0 M)).toAnthropicRelativeGroupLaw.nsmul
    (𝟙 _) 3
    ((projectiveCommGroupScheme (classifierNativeCurve R0 M)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) N (classifierNativeSection R0 M P)) = _
  rw [← classifierNativeSection_nsmul R0 M N P,
    ← classifierNativeSection_nsmul R0 M 3]
  apply congrArg (classifierNativeSection R0 M)
  change (nativeCyclicHigherMarkedFamily W e (d*N) he hu A B hb).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
    (𝟙 _) 3
    ((nativeCyclicHigherMarkedFamily W e (d*N) he hu A B hb).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) N (cyclicMiddleMatrixFirst W e d N he hu A B hb C)) = _
  rw [← cyclicMiddleMatrixSourceLift_image W e d N he hu A B hb C,
    CommGroupSchemeOver.cyclicImageFirst_nsmul,
    CommGroupSchemeOver.cyclicImageFirst_nsmul]
  rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixNativeFirst_kernel
