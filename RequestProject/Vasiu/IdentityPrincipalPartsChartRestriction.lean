import RequestProject.Vasiu.IdentityDivisorCanonicalSection
import RequestProject.Vasiu.ModuleFrameCoefficientRestriction

/-! # The original identity parameter and divisor frame restrict together -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem identity_principal_parts_chart_restriction
    (U U' : A.carrier.affineOpens) (hU : U'.1 ≤ U.1)
    (t : Γ(A.carrier, U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier, U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t}) (n : ℕ)
    (η : Γ(A.identityDivisorModule n, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1)
    (hcan : Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier, U.1)) =
      HSMul.hSMul (α := Γ(A.carrier, U.1))
        (β := Γ(A.identityDivisorModule n, U.1)) (t ^ n) η) :
    let t' := A.carrier.presheaf.map (homOfLE hU).op t
    let η' := (A.identityDivisorModule n).presheaf.map (homOfLE hU).op η
    t' ∈ nonZeroDivisors Γ(A.carrier, U'.1) ∧
      A.one.ker.ideal U' = Ideal.span {t'} ∧
      Scheme.Modules.IsFrameOn η' U'.1 ∧
      Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U'.1
          (1 : Γ(A.carrier, U'.1)) =
        HSMul.hSMul (α := Γ(A.carrier, U'.1))
          (β := Γ(A.identityDivisorModule n, U'.1)) (t' ^ n) η' := by
  dsimp only
  refine ⟨affineRestriction_mem_nonZeroDivisors U U' hU ht, ?_,
    (hη.map (homOfLE hU)).mono hU, ?_⟩
  · rw [← A.one.ker.map_ideal (U := U') (V := U) hU, hI,
      Ideal.map_span, Set.image_singleton]
    rfl
  · simpa only [map_pow] using!
      Scheme.Modules.unitMap_frame_coefficient_restrict
        (A.unitToIdentityDivisor n) U.1 U'.1 hU η (t ^ n) hcan

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identity_principal_parts_chart_restriction
