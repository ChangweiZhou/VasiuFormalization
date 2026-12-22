import RequestProject.Vasiu.NativeCubicSectionTranslationCoefficient
import RequestProject.Vasiu.NativeCubicCyclicCoefficientLabels
import RequestProject.Vasiu.IntrinsicBasisCyclicTranslation

/-! The actual ordered modular translations commute with coefficient change.
Torsion identities are only the typing witnesses of the native index hom;
all label readbacks are proved from the original marked sections. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
variable (n : ℕ) [NeZero n]
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hP : (schemeHomOverToOverHom P)^n = 1)
variable (hQ : (schemeHomOverToOverHom Q)^n = 1)
variable (hP' : (schemeHomOverToOverHom (cyclicCoefficientSection W f P))^n = 1)
variable (hQ' : (schemeHomOverToOverHom (cyclicCoefficientSection W f Q))^n = 1)

theorem cyclicBasisTranslation_coefficient (c : ZMod n) :
    ((projectiveCommGroupScheme (W.map f)).cyclicBasisTranslation n
      (cyclicCoefficientSection W f P) (cyclicCoefficientSection W f Q) hP' hQ' c).hom ≫
      projectiveCoefficientMap W f =
    projectiveCoefficientMap W f ≫
      ((projectiveCommGroupScheme W).cyclicBasisTranslation n P Q hP hQ c).hom := by
  dsimp only [CommGroupSchemeOver.cyclicBasisTranslation]
  apply sectionTranslation_coefficient W f
  change ((projectiveCommGroupScheme (W.map f)).drinfeldIndexHom (𝟙 _)
      (cyclicCoefficientSection W f P) (cyclicCoefficientSection W f Q) hP' hQ'
      (Multiplicative.ofAdd (c,0))).left ≫ projectiveCoefficientMap W f =
    Spec.map (CommRingCat.ofHom f) ≫
      ((projectiveCommGroupScheme W).drinfeldIndexHom (𝟙 _) P Q hP hQ
        (Multiplicative.ofAdd (c,0))).left
  rw [CommGroupSchemeOver.drinfeldIndexHom_left,CommGroupSchemeOver.drinfeldIndexHom_left]
  exact cyclicCoefficientSection_basisTuple W f P Q n (DrinfeldIndex.pairEquiv (c,0))

#print axioms cyclicBasisTranslation_coefficient
end VasiuICM.WeierstrassCubic
