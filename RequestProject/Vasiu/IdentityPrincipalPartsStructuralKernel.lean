import RequestProject.Vasiu.IdentityPrincipalPartsSectionKernel
import RequestProject.Vasiu.AbelianSchemeReducedNoetherianSectionMaps

/-! # The actual structural kernel on whole base preimages

Over a reduced locally noetherian base, a positive-divisor section has
zero principal part precisely when it is the original canonical section
multiplied by a unique original base function. Surjectivity onto principal
parts is not asserted.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]
  [AlgebraicGeometry.IsReduced S] [IsLocallyNoetherian S]

theorem identityPrincipalPartsProjection_structural_kernel
    (n : ℕ) (V : S.Opens)
    (z : Γ(A.identityDivisorModule n, A.hom ⁻¹ᵁ V))
    (hz : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) (A.hom ⁻¹ᵁ V) z = 0) :
    ∃! b : Γ(S, V), Scheme.Modules.Hom.app (A.unitToIdentityDivisor n)
      (A.hom ⁻¹ᵁ V) ((A.hom.app V).hom b) = z := by
  obtain ⟨a, ha⟩ := A.identityPrincipalPartsProjection_section_kernel n (A.hom ⁻¹ᵁ V) z hz
  obtain ⟨b, hb⟩ := (A.app_bijective_of_reduced_locallyNoetherian_base V).2 a
  refine ⟨b, ?_, ?_⟩
  · simpa only [hb] using! ha
  · intro c hc
    apply (A.app_bijective_of_reduced_locallyNoetherian_base V).1
    apply A.unitToIdentityDivisor_app_injective n (A.hom ⁻¹ᵁ V)
    exact hc.trans (by simpa only [hb] using! ha.symm)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsProjection_structural_kernel
