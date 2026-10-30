import RequestProject.Vasiu.NativeCyclicHigherMarkedHomDivisibility
import RequestProject.Vasiu.CyclicDegreeTargetScalarHEq

/-! Dependent label transport on the SAME marked quotient under SAME-base
source lowering. Scalar readbacks are retained; no cross-ring naturality
or separately chosen target comparison is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
theorem nativeCyclicHigherMarkedFirst_divisibility
    {R : Type} [CommRing R] [IsNoetherianRing R]
    (W : WeierstrassCurve R) [W.IsElliptic]
    (d N M : ℕ) [NeZero d] [NeZero N] [NeZero M] (hNM : N ∣ M) (hd : 2 ≤ d)
    (hunit : IsUnit ((d*(3*M) : ℕ) : R))
    (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
    (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*M)) (𝟙 _) A B) :
    HEq (nativeCyclicHigherMarkedFirst W d N hd
      (nativeCyclicHigherSource_lowerUnit d N M hNM hunit)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) A)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) B)
      (nativeCyclicHigherSource_lowerBasis W d N M hNM hd hunit A B hupper))
      ((nativeCyclicHigherMarkedFamily W d M hd hunit A B hupper).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) (M/N) (nativeCyclicHigherMarkedFirst W d M hd hunit A B hupper)) := by
  have hF := nativeCyclicHigherMarkedFamily_divisibility W d N M hNM hd hunit A B hupper
  have hG := congrArg (fun F : OriginalMarkedFamily R => F.family.toCommGroupSchemeOver) hF
  exact (projectiveCommGroupScheme W).cyclicImageFirst_heq_nsmul _ _ hG
    (nativeCyclicHigherMarkedHom W d N hd
      (nativeCyclicHigherSource_lowerUnit d N M hNM hunit)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) A)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) B)
      (nativeCyclicHigherSource_lowerBasis W d N M hNM hd hunit A B hupper))
    (nativeCyclicHigherMarkedHom W d M hd hunit A B hupper)
    (nativeCyclicHigherMarkedHom_divisibility W d N M hNM hd hunit A B hupper)
    (M/N) A

theorem nativeCyclicHigherMarkedSecond_divisibility
    {R : Type} [CommRing R] [IsNoetherianRing R]
    (W : WeierstrassCurve R) [W.IsElliptic]
    (d N M : ℕ) [NeZero d] [NeZero N] [NeZero M] (hNM : N ∣ M) (hd : 2 ≤ d)
    (hunit : IsUnit ((d*(3*M) : ℕ) : R))
    (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
    (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*M)) (𝟙 _) A B) :
    HEq (nativeCyclicHigherMarkedSecond W d N hd
      (nativeCyclicHigherSource_lowerUnit d N M hNM hunit)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) A)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) B)
      (nativeCyclicHigherSource_lowerBasis W d N M hNM hd hunit A B hupper))
      ((nativeCyclicHigherMarkedFamily W d M hd hunit A B hupper).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (𝟙 _) (M/N) (nativeCyclicHigherMarkedSecond W d M hd hunit A B hupper)) := by
  have hF := nativeCyclicHigherMarkedFamily_divisibility W d N M hNM hd hunit A B hupper
  have hG := congrArg (fun F : OriginalMarkedFamily R => F.family.toCommGroupSchemeOver) hF
  exact (projectiveCommGroupScheme W).cyclicDegreeImageSecond_heq_nsmul _ _ hG
    (nativeCyclicHigherMarkedHom W d N hd
      (nativeCyclicHigherSource_lowerUnit d N M hNM hunit)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) A)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) B)
      (nativeCyclicHigherSource_lowerBasis W d N M hNM hd hunit A B hupper))
    (nativeCyclicHigherMarkedHom W d M hd hunit A B hupper)
    (nativeCyclicHigherMarkedHom_divisibility W d N M hNM hd hunit A B hupper)
    d (M/N) B
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherMarkedFirst_divisibility
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherMarkedSecond_divisibility
