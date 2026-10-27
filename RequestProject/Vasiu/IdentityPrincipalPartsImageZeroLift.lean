import RequestProject.Vasiu.ModuleConnectingImageZeroLift
import RequestProject.Vasiu.IdentityPrincipalPartsDerivedObstruction

/-! Source-only: native abelian H¹ detection of the actual original
principal-parts boundary yields its actual global positive-divisor lift. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Only this specified principal-parts boundary is required to have zero
abelian image. No entire Ext comparison map is assumed injective. -/
theorem identityPrincipalParts_lift_of_abelianObstruction_eq_zero
    (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n, ⊤))
    (hz : moduleExtToAbelianH A.carrier
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) 1
      (A.identityPrincipalPartsDerivedObstruction n z) = 0) :
    ∃ w : Γ(A.identityDivisorModule n, ⊤),
      Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) ⊤ w = z :=
  moduleSection_lift_of_connectingImage_eq_zero
    (A.identityDivisorShortComplex_shortExact n) z hz

theorem identityPrincipalPartsDerivedObstruction_eq_zero_of_abelianImage
    (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n, ⊤))
    (hz : moduleExtToAbelianH A.carrier
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) 1
      (A.identityPrincipalPartsDerivedObstruction n z) = 0) :
    A.identityPrincipalPartsDerivedObstruction n z = 0 :=
  (A.identityPrincipalPartsDerivedObstruction_eq_zero_iff n z).mpr
    (A.identityPrincipalParts_lift_of_abelianObstruction_eq_zero n z hz)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_lift_of_abelianObstruction_eq_zero
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsDerivedObstruction_eq_zero_of_abelianImage
