import RequestProject.Vasiu.NativeCyclicNormalizedThreeClassifier
import RequestProject.Vasiu.NativeCyclicUpperBasisTargetBasisNoetherian

/-! A single ORIGINAL full d*3 basis produces the cyclic target classifier.
The lower d-basis, kernel alignment, and unit-three hypothesis are all derived.
The output coefficient map may change the coefficient point but preserves the
original ground. There is no supplied target model or target marking. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open StandardModularIntegralLevelThree AbelianSchemeCore
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d : ℕ) [NeZero d] (hd : 2 ≤ d) (hunit : IsUnit ((d*3 : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*3) (𝟙 _) A B)

def nativeCyclicUpperThreeMarkedFamily : OriginalMarkedFamily R := by
  let P := (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3 A
  let Q := (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3 B
  have h3 : IsUnit (3 : R) := by
    have hm : IsUnit ((d : R)*(3 : R)) := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using! hunit
    exact isUnit_of_mul_isUnit_right hm
  exact nativeCyclicNormalizedThreeMarkedFamily W d
    (nativeCyclicUpperDegreeUnit d 3 hunit) P Q hd
    (nativeCyclicUpperBasis_lower W d 3 hd hunit A B hupper) A B hupper
    (nativeCyclicUpperBasis_first_normalization W 3 A) h3

variable (R0 : Type) [CommRing R0] [Algebra R0 R]

def nativeCyclicUpperThreeCoefficientMap : VasiuICM.StandardModularIntegralLevelThree.CoordinateRing R0 →ₐ[R0] R :=
  OriginalMarkedFamily.classifierAlgHom R0
    (nativeCyclicUpperThreeMarkedFamily W d hd hunit A B hupper)

theorem nativeCyclicUpperThreeCoefficientMap_markedIso :
    let M := nativeCyclicUpperThreeMarkedFamily W d hd hunit A B hupper
    let φ := nativeCyclicUpperThreeCoefficientMap W d hd hunit A B hupper R0
    ∃ e : M.family.carrier ≅ (universalMarkedPullbackObject R0 φ).carrier,
      OriginalMarkedCarrierComparison M.family (universalMarkedPullbackObject R0 φ)
        M.first M.second (universalMarkedPullbackFirst R0 φ)
        (universalMarkedPullbackSecond R0 φ) e := by
  let M := nativeCyclicUpperThreeMarkedFamily W d hd hunit A B hupper
  exact ⟨OriginalMarkedFamily.classifierPullbackIso R0 M,
    OriginalMarkedFamily.classifierPullbackIso_spec R0 M⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicUpperThreeMarkedFamily
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicUpperThreeCoefficientMap_markedIso
