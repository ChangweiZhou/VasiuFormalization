import RequestProject.Vasiu.OriginalDivisorLeadingCoefficientKernel
import RequestProject.Vasiu.IdentityPrincipalPartsSectionKernel

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Actual unit sections have zero positive leading coefficient. -/
theorem identityDivisor_unit_leadingCoefficient_zero
    (n : ℕ) (hn : 0 < n) (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hpre : A.one ⁻¹ᵁ U.1 = V.1) (t : Γ(A.carrier,U.1))
    (ht : IdentityChart.augmentationRingHom A.one U V hpre t = 0)
    (ξ : Γ((A.one.ker ^ n).toModules,U.1))
    (hξ : Hom.app (A.one.ker ^ n).toModulesι U.1 ξ = t^n)
    (a : Γ(A.carrier,U.1)) :
    IdentityChart.augmentationRingHom A.one U V hpre
      (A.identityDivisorFrameCoefficient n U.1 ξ
        (Hom.app (A.unitToIdentityDivisor n) U.1 a)) = 0 := by
  have ha : Hom.app (A.unitToIdentityDivisor n) U.1 a =
      a • Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier,U.1)) := by
    simpa only [smul_eq_mul,mul_one] using!
      (Hom.app_smul (A.unitToIdentityDivisor n) a (1 : Γ(A.carrier,U.1)))
  have he : A.identityDivisorFrameCoefficient n U.1 ξ
      (Hom.app (A.unitToIdentityDivisor n) U.1 a) = a * t^n := by
    rw [ha]
    change (show Γ(A.carrier,U.1) from localHomEval
      (a • Hom.app (unitToLocalHom (A.one.ker ^ n).toModulesι) U.1
        (1 : Γ(A.carrier,U.1))) ξ) = a * t^n
    rw [localHomEval_smul,unitToLocalHom_app_one_eval,hξ]
    rfl
  rw [he,map_mul,map_pow,ht,zero_pow (Nat.ne_of_gt hn),mul_zero]

/-- Leading coefficient depends only on the actual principal part, proved
using the section-kernel theorem rather than a formal cokernel identification. -/
theorem identityDivisor_leadingCoefficient_eq_of_principalParts_eq
    (n : ℕ) (hn : 0 < n) (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hpre : A.one ⁻¹ᵁ U.1 = V.1) (t : Γ(A.carrier,U.1))
    (ht : IdentityChart.augmentationRingHom A.one U V hpre t = 0)
    (ξ : Γ((A.one.ker ^ n).toModules,U.1))
    (hξ : Hom.app (A.one.ker ^ n).toModulesι U.1 ξ = t^n)
    (s z : Γ(A.identityDivisorModule n,U.1))
    (hp : Hom.app (A.identityPrincipalPartsProjection n) U.1 s =
      Hom.app (A.identityPrincipalPartsProjection n) U.1 z) :
    IdentityChart.augmentationRingHom A.one U V hpre
      (A.identityDivisorFrameCoefficient n U.1 ξ s) =
    IdentityChart.augmentationRingHom A.one U V hpre
      (A.identityDivisorFrameCoefficient n U.1 ξ z) := by
  have hz : Hom.app (A.identityPrincipalPartsProjection n) U.1 (s-z) = 0 := by
    rw [_root_.map_sub,hp,sub_self]
  obtain ⟨a,ha⟩ := A.identityPrincipalPartsProjection_section_kernel n U.1 (s-z) hz
  have hzero := A.identityDivisor_unit_leadingCoefficient_zero n hn U V hpre t ht ξ hξ a
  rw [ha] at hzero
  apply sub_eq_zero.mp
  convert hzero using 1
  rw [← map_sub]
  rfl

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_leadingCoefficient_eq_of_principalParts_eq
