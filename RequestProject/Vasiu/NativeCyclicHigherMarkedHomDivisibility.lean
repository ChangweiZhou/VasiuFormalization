import RequestProject.Vasiu.NativeCyclicHigherMarkedFamilyDivisibility
import RequestProject.Vasiu.NativeCyclicHigherMarkedFamilyData
import RequestProject.Vasiu.NativeCyclicQuotientHomSectionEquality

/-! SAME-base divisibility lowering produces literally the same marked
quotient family. The defining d*3 source sections agree by scalar
composition; only proofs of units/fullness differ. No independently chosen
target, coefficient-basechange assertion or geometric comparison is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic

theorem nativeCyclicHigherMarkedHom_divisibility
    {R : Type} [CommRing R] [IsNoetherianRing R]
    (W : WeierstrassCurve R) [W.IsElliptic]
    (d N M : ℕ) [NeZero d] [NeZero N] [NeZero M] (hNM : N ∣ M) (hd : 2 ≤ d)
    (hunit : IsUnit ((d*(3*M) : ℕ) : R))
    (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
    (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*M)) (𝟙 _) A B) :
    HEq (nativeCyclicHigherMarkedHom W d N hd
      (nativeCyclicHigherSource_lowerUnit d N M hNM hunit)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) A)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) B)
      (nativeCyclicHigherSource_lowerBasis W d N M hNM hd hunit A B hupper))
    (nativeCyclicHigherMarkedHom W d M hd hunit A B hupper) := by
  unfold nativeCyclicHigherMarkedHom
  dsimp only
  apply nativeCyclicQuotientHom_heq_of_sections_eq
  · exact congrArg (fun P => (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3 P)
      ((projectiveCommGroupScheme W).nsmul_divisibility_lower N M hNM A)
  · exact congrArg (fun Q => (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3 Q)
      ((projectiveCommGroupScheme W).nsmul_divisibility_lower N M hNM B)
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherMarkedHom_divisibility
