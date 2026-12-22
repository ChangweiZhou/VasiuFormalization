import RequestProject.Vasiu.OriginalDivisorGlobalOrderImage
import RequestProject.Vasiu.OriginalDivisorLeadingCoefficientKernel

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

/-- Actual leading coefficient detects the GLOBAL adjacent pole filtration,
not merely its chart restriction. The identity neighborhood and all scalar
transports remain literal. -/
theorem identityDivisor_leading_coefficient_zero_iff_global_order_image
    (n : ℕ) (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier,U.1)) (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξn : Γ((A.one.ker ^ n).toModules,U.1)) (hframe : IsFrameOn ξn U.1)
    (ξnext : Γ((A.one.ker ^ (n+1)).toModules,U.1))
    (hnextframe : IsFrameOn ξnext U.1)
    (hξn : Hom.app (A.one.ker ^ n).toModulesι U.1 ξn = t^n)
    (hξnext : Hom.app (A.one.ker ^ (n+1)).toModulesι U.1 ξnext = t^(n+1))
    (s : Γ(A.identityDivisorModule (n+1),A.hom ⁻¹ᵁ V.1)) :
    IdentityChart.augmentationRingHom A.one U V hpre
      (((A.identityDivisorModule (n+1)).presheaf.map (homOfLE hUV).op s).eval ξnext) = 0 ↔
      ∃ a : Γ(A.identityDivisorModule n,A.hom ⁻¹ᵁ V.1),
        Hom.app (A.identityDivisorOrderMap (Nat.le_succ n)) (A.hom ⁻¹ᵁ V.1) a = s := by
  exact (A.identityDivisor_leading_coefficient_zero_iff_local_order_image
    n U V hpre t hI ξn hframe ξnext hnextframe hξn hξnext _).trans
    (A.identityDivisor_order_image_iff_identity_chart (Nat.le_succ n)
      V.1 U.1 hUV hpre s).symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_leading_coefficient_zero_iff_global_order_image
