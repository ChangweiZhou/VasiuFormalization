import RequestProject.Vasiu.OriginalDivisorEvalProduct
import RequestProject.Vasiu.OriginalDivisorNativeLeadingCoefficient
import RequestProject.Vasiu.OriginalDivisorBaseMultiplication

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

/-- Literal native leading coefficients of the actual base-open product multiply.
All three frames are dual to ideal frames for the same Cartier equation. -/
theorem identityDivisorBaseProduct_leadingCoefficient
    (m n : ℕ) (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (ξ : Γ((A.one.ker ^ m).toModules,U.1)) (hξ : IsFrameOn ξ U.1)
    (ζ : Γ((A.one.ker ^ n).toModules,U.1)) (hζ : IsFrameOn ζ U.1)
    (ω : Γ((A.one.ker ^ (m+n)).toModules,U.1)) (hω : IsFrameOn ω U.1)
    (hm : Hom.app (A.one.ker ^ m).toModulesι U.1 ξ = t^m)
    (hn : Hom.app (A.one.ker ^ n).toModulesι U.1 ζ = t^n)
    (hmn : Hom.app (A.one.ker ^ (m+n)).toModulesι U.1 ω = t^(m+n))
    (s : Γ((pushforward A.hom).obj (A.identityDivisorModule m),V.1))
    (z : Γ((pushforward A.hom).obj (A.identityDivisorModule n),V.1)) :
    A.identityDivisorLeadingCoefficient (m+n) U V hUV hpre ω
        (A.identityDivisorBaseProduct m n V.1 s z) =
      A.identityDivisorLeadingCoefficient m U V hUV hpre ξ s *
        A.identityDivisorLeadingCoefficient n U V hUV hpre ζ z := by
  rw [A.identityDivisorLeadingCoefficient_apply,A.identityDivisorLeadingCoefficient_apply,
    A.identityDivisorLeadingCoefficient_apply]
  have hr := (A.identityDivisorBilinearProduct m n).naturality hUV le_top
    (s : Γ(A.identityDivisorModule m,A.hom ⁻¹ᵁ V.1))
    (z : Γ(A.identityDivisorModule n,A.hom ⁻¹ᵁ V.1))
  change (A.identityDivisorModule (m+n)).presheaf.map (homOfLE hUV).op
    (A.identityDivisorBaseProduct m n V.1 s z) = _ at hr
  rw [hr,A.identityDivisor_product_frameCoefficient m n U.1 t ht ξ hξ ζ hζ ω hω hm hn hmn,
    map_mul]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorBaseProduct_leadingCoefficient
