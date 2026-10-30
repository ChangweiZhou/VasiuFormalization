import RequestProject.Vasiu.NativeCyclicNestedDegreeNormalizedInput
import RequestProject.Vasiu.OriginalMarkedClassifierNativeMultiples
import RequestProject.Vasiu.CyclicDegreeTargetScalarReadbacks

/-! The actual second quotient kernel generator equals the normalized image of
 the original direct degree-e*d generator. No generator alignment is assumed. -/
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

theorem cyclicNestedDegreeNativeFirst_kernel :
    (projectiveCommGroupScheme (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) 3
      ((projectiveCommGroupScheme (cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb)).toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) N (cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb)) =
    classifierNativeSection R0 (cyclicNestedDegreeMarkedSource W e d N he hu A B hb)
      ((projectiveCommGroupScheme W).cyclicImageFirst
        (nativeCyclicHigherMarkedFamily W e (d*N) he hu A B hb).family.toCommGroupSchemeOver
        (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb)
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
          ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N A))) := by
  let M := cyclicNestedDegreeMarkedSource W e d N he hu A B hb
  let P := nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb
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
      (𝟙 _) N ((projectiveCommGroupScheme W).cyclicImageFirst _
        (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb) A)) = _
  rw [CommGroupSchemeOver.cyclicImageFirst_nsmul,CommGroupSchemeOver.cyclicImageFirst_nsmul]


end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeNativeFirst_kernel
