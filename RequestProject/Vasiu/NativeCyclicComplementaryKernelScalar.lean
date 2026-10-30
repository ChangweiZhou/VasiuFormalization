import RequestProject.Vasiu.NativeCyclicComplementaryNormalizedInput
import RequestProject.Vasiu.OriginalMarkedClassifierNativeMultiples
import RequestProject.Vasiu.CyclicDegreeImageNestedKernelScalar

/-! The actual second quotient kernel generator equals the normalized image of
 the original second full-d generator. No generator alignment is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*(d*N))) (𝟙 _) A B)

theorem cyclicComplementaryNativeFirst_kernel :
    (projectiveCommGroupScheme (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) 3
      ((projectiveCommGroupScheme (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb)).toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) N (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)) =
    classifierNativeSection R0 (cyclicComplementaryMarkedSource W d N hd hu A B hb)
      ((projectiveCommGroupScheme W).cyclicImageFirst
        (nativeCyclicHigherMarkedFamily W d (d*N) hd hu A B hb).family.toCommGroupSchemeOver
        (nativeCyclicHigherMarkedHom W d (d*N) hd hu A B hb)
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
          ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*N) B))) := by
  let M := cyclicComplementaryMarkedSource W d N hd hu A B hb
  let P := nativeCyclicHigherMarkedSecond W d (d*N) hd hu A B hb
  change (projectiveCommGroupScheme (classifierNativeCurve R0 M)).toAnthropicRelativeGroupLaw.nsmul
    (𝟙 _) 3
    ((projectiveCommGroupScheme (classifierNativeCurve R0 M)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) N (classifierNativeSection R0 M P)) = _
  rw [← classifierNativeSection_nsmul R0 M N P,
    ← classifierNativeSection_nsmul R0 M 3]
  exact congrArg (classifierNativeSection R0 M)
    ((projectiveCommGroupScheme W).cyclicDegreeImageSecond_nested_kernel
      (nativeCyclicHigherMarkedFamily W d (d*N) hd hu A B hb).family.toCommGroupSchemeOver
      (nativeCyclicHigherMarkedHom W d (d*N) hd hu A B hb) d N B)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryNativeFirst_kernel
