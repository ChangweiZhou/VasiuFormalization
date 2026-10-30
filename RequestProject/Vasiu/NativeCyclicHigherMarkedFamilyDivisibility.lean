import RequestProject.Vasiu.NativeCyclicHigherSourceDivisibilityLower
import RequestProject.Vasiu.NativeCyclicHigherMarkedFamilyData

/-! SAME-base divisibility lowering produces literally the same marked
quotient family. The defining d*3 source sections agree by scalar
composition; only proofs of units/fullness differ. No independently chosen
target, coefficient-basechange assertion or geometric comparison is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic

theorem nativeCyclicHigherMarkedFamily_divisibility
    {R : Type} [CommRing R] [IsNoetherianRing R]
    (W : WeierstrassCurve R) [W.IsElliptic]
    (d N M : ℕ) [NeZero d] [NeZero N] [NeZero M] (hNM : N ∣ M) (hd : 2 ≤ d)
    (hunit : IsUnit ((d*(3*M) : ℕ) : R))
    (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
    (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*M)) (𝟙 _) A B) :
    nativeCyclicHigherMarkedFamily W d N hd
      (nativeCyclicHigherSource_lowerUnit d N M hNM hunit)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) A)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) B)
      (nativeCyclicHigherSource_lowerBasis W d N M hNM hd hunit A B hupper) =
    nativeCyclicHigherMarkedFamily W d M hd hunit A B hupper := by
  unfold nativeCyclicHigherMarkedFamily
  simp only [(projectiveCommGroupScheme W).nsmul_divisibility_lower N M hNM]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherMarkedFamily_divisibility
