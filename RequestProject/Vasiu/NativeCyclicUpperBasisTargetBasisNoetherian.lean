import RequestProject.Vasiu.NativeCyclicUpperBasisLowerNormalization
import RequestProject.Vasiu.NativeCyclicNormalizedTargetBasisNoetherian

/-! Original-upper-only cyclic quotient basis. The lower d-basis, its unit
hypothesis and its compatibility with the upper first generator are all
produced from a single full dN basis. The target is the actual cyclic
quotient for those produced lower sections, not a supplied elliptic model.
Noetherian ground and invertible dN remain explicit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic

theorem nativeCyclicUpperDegreeUnit {R : Type} [CommRing R]
    (d N : ℕ) (hunit : IsUnit ((d*N : ℕ) : R)) : IsUnit (d : R) := by
  have hm : IsUnit ((d : R)*(N : R)) := by simpa only [Nat.cast_mul] using! hunit
  exact isUnit_of_mul_isUnit_left hm

theorem nativeCyclicUpperBasis_target_noetherian
    {R : Type} [CommRing R] [IsNoetherianRing R]
    (W : WeierstrassCurve R) [W.IsElliptic]
    (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
    (hunit : IsUnit ((d*N : ℕ) : R))
    (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*N) (𝟙 _) A B) :
    let P := (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N A
    let Q := (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N B
    let hu := nativeCyclicUpperDegreeUnit d N hunit
    let hb := nativeCyclicUpperBasis_lower W d N hd hunit A B hupper
    let H := nativeCyclicQuotientCommGroup W d hu P Q hd hb
    let φ := (nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom
    H.IsDrinfeldBasisOver N (𝟙 _)
      ((projectiveCommGroupScheme W).cyclicImageFirst H φ A)
      ((projectiveCommGroupScheme W).cyclicDegreeImageSecond H d φ B) := by
  dsimp only
  exact nativeCyclicNormalizedTarget_isDrinfeldBasis_noetherian W d
    (nativeCyclicUpperDegreeUnit d N hunit)
    ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N A)
    ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N B)
    hd (nativeCyclicUpperBasis_lower W d N hd hunit A B hupper)
    N A B hupper (nativeCyclicUpperBasis_first_normalization W N A) hunit
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicUpperBasis_target_noetherian
