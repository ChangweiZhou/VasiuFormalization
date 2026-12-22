import RequestProject.Vasiu.NativeCubicCyclicTranslationCoefficient
import RequestProject.Vasiu.NativeCubicCyclicOverlapEquivariance

/-! Exact original cyclic action equivariance under the produced coefficient
markings and full basis. No torsion proof or equivariance premise is supplied. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
variable (n : ℕ) [NeZero n]
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicAmbientTranslation_coefficient (c : Multiplicative (ZMod n)) :
    nativeCyclicAmbientTranslation (W.map f) n
      (cyclicCoefficientSection W f P) (cyclicCoefficientSection W f Q) hn
      (cyclicCoefficientSection_basis W f P Q n hb) c ≫ projectiveCoefficientMap W f =
    projectiveCoefficientMap W f ≫ nativeCyclicAmbientTranslation W n P Q hn hb c := by
  dsimp only [nativeCyclicAmbientTranslation]
  exact cyclicBasisTranslation_coefficient W f n P Q _ _ _ _ c.toAdd

#print axioms nativeCyclicAmbientTranslation_coefficient
end VasiuICM.WeierstrassCubic
