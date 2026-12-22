import RequestProject.Vasiu.IntrinsicIntegralAllThreePowerGoodReduction
import RequestProject.Vasiu.NativeCubicCurveIdentityBasisTransport

/-! A minimal native fraction-field equation needs no supplied integral model:
use its actual integralModel and exact coefficient base-change equality. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian WeierstrassCurve
namespace VasiuICM.WeierstrassCubic
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

theorem intrinsicMinimalAllThreePower_isGoodReduction
    (W : WeierstrassCurve K) [W.IsElliptic] [IsMinimal R W]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hfull : ∀ n : ℕ, ∃ P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme W).hom,
      (projectiveCommGroupScheme W).IsDrinfeldBasisOver (3^n) (𝟙 _) P Q) :
    HasGoodReduction R W := by
  let Wi := integralModel R W
  have he : Wi.baseChange K = W := baseChange_integralModel_eq R W
  letI : (Wi.baseChange K).IsElliptic := he.symm ▸ inferInstance
  letI : IsMinimal R (Wi.baseChange K) := he.symm ▸ inferInstance
  have hall : ∀ n : ℕ, ∃ A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (Wi.baseChange K)).hom,
      (projectiveCommGroupScheme (Wi.baseChange K)).IsDrinfeldBasisOver (3^n) (𝟙 _) A B := by
    intro n
    obtain ⟨A,B,hAB⟩ := hfull n
    exact ⟨_,_,nativeCurveIdentitySectionEquiv_basis W (Wi.baseChange K) he.symm (3^n) A B hAB⟩
  have hg := intrinsicIntegralAllThreePower_isGoodReduction Wi h2 h3 hall
  constructor
  have hv := hg.goodReduction
  simpa only [he] using! hv

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicMinimalAllThreePower_isGoodReduction
