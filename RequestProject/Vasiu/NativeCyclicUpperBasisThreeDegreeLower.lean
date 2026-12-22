import RequestProject.Vasiu.NativeCyclicUpperBasisTargetBasisNoetherian

/-! The SAME original full d*(3N) basis yields the d*3 basis used to choose
the cyclic quotient. Only associativity of natural-number multiplication
and the checked lower-basis producer are used; no compatible basis is input. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic

theorem nativeCyclicUpperThreeDegreeUnit {R : Type} [CommRing R]
    (d N : ℕ) (hunit : IsUnit ((d*(3*N) : ℕ) : R)) : IsUnit ((d*3 : ℕ) : R) := by
  apply nativeCyclicUpperDegreeUnit (d*3) N
  simpa only [Nat.mul_assoc] using! hunit

theorem nativeCyclicUpperBasis_lowerThreeDegree
    {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
    (hunit : IsUnit ((d*(3*N) : ℕ) : R))
    (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) A B) :
    (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*3) (𝟙 _)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N A)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N B) := by
  have hunit' : IsUnit (((d*3)*N : ℕ) : R) := by simpa only [Nat.mul_assoc] using! hunit
  have hupper' : (projectiveCommGroupScheme W).IsDrinfeldBasisOver ((d*3)*N) (𝟙 _) A B := by
    simpa only [Nat.mul_assoc] using! hupper
  exact nativeCyclicUpperBasis_lower W (d*3) N (by omega) hunit' A B hupper'
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicUpperBasis_lowerThreeDegree
