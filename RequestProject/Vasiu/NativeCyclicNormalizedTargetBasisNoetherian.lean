import RequestProject.Vasiu.NativeCyclicNormalizedTargetBasisOfEtale
import RequestProject.Vasiu.NativeCyclicQuotientTorsionEtale

/-! Actual full N-basis on the SAME constructed cyclic quotient, from a
normalized upper full dN-basis. Target torsion étaleness is produced, not
assumed. Noetherian ground, original ellipticity/unit levels and the exact
upper-generator normalization remain explicit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
theorem nativeCyclicNormalizedTarget_isDrinfeldBasis_noetherian
    {R : Type} [CommRing R] [IsNoetherianRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (d : ℕ) [NeZero d] (hu : IsUnit (d : R))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hd : 2 ≤ d)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver d (𝟙 _) P Q)
    (N : ℕ) [NeZero N]
    (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*N) (𝟙 _) A B)
    (hAP : (schemeHomOverToOverHom A)^N = schemeHomOverToOverHom P)
    (hunit : IsUnit ((d*N : ℕ) : R)) :
    (nativeCyclicQuotientCommGroup W d hu P Q hd hb).IsDrinfeldBasisOver N (𝟙 (Spec (CommRingCat.of R)))
      ((projectiveCommGroupScheme W).cyclicImageFirst (nativeCyclicQuotientCommGroup W d hu P Q hd hb) (nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom A) ((projectiveCommGroupScheme W).cyclicDegreeImageSecond (nativeCyclicQuotientCommGroup W d hu P Q hd hb) d (nativeCyclicQuotientGroupHom W d hu P Q hd hb).hom.hom B) := by
  have hN : IsUnit (N : R) := by
    have hmul : IsUnit ((d : R) * (N : R)) := by
      simpa only [Nat.cast_mul] using! hunit
    exact isUnit_of_mul_isUnit_right hmul
  letI := nativeCyclicQuotient_torsion_etale W d hu P Q hd hb N hN
  exact nativeCyclicNormalizedTarget_isDrinfeldBasis W d hu P Q hd hb N A B hupper hAP hunit
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicNormalizedTarget_isDrinfeldBasis_noetherian
