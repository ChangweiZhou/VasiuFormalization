import RequestProject.Vasiu.NativeCyclicUpperBasisThreeDegreeLower
import RequestProject.Vasiu.CyclicDegreeTargetScalarReadbacks

/-! A full 3N target basis on the quotient chosen using the lowered d*3
source marking. The cyclic quotient is chosen ONCE from [3]([N]A), not
chosen again at the higher target level. The generic scalar readbacks
identify the lower target marking with the original full-three image pair. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic

theorem nativeCyclicSameThreeMarked_higherBasis
    {R : Type} [CommRing R] [IsNoetherianRing R]
    (W : WeierstrassCurve R) [W.IsElliptic]
    (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
    (hunit : IsUnit ((d*(3*N) : ℕ) : R))
    (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) A B) :
    let A₀ := (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N A
    let B₀ := (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N B
    let hu₀ := nativeCyclicUpperThreeDegreeUnit d N hunit
    let hb₀ := nativeCyclicUpperBasis_lowerThreeDegree W d N hd hunit A B hupper
    let P := (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3 A₀
    let Q := (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3 B₀
    let hu := nativeCyclicUpperDegreeUnit d 3 hu₀
    let hb := nativeCyclicUpperBasis_lower W d 3 hd hu₀ A₀ B₀ hb₀
    let H := nativeCyclicQuotientCommGroup W d hu P Q hd hb
    let φ := (nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom
    H.IsDrinfeldBasisOver (3*N) (𝟙 _)
      ((projectiveCommGroupScheme W).cyclicImageFirst H φ A)
      ((projectiveCommGroupScheme W).cyclicDegreeImageSecond H d φ B) := by
  dsimp only
  apply nativeCyclicNormalizedTarget_isDrinfeldBasis_noetherian
  · exact hupper
  · exact (projectiveCommGroupScheme W).nestedThreeLowerSection_power N A
  · exact hunit

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicSameThreeMarked_higherBasis
