import RequestProject.Vasiu.IdentityPrincipalPartsOffImage
import RequestProject.Vasiu.IdentityPrincipalPartsSectionKernel

/-! # The original canonical section frames the divisor away from the identity

The frame is the image of the literal unit section. Surjectivity is deduced
from the proved section kernel and vanishing of original principal parts.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem identityDivisor_unit_section_frame_off_identity
    (n : ℕ) (W : A.carrier.Opens)
    (hW : ∀ p ∈ W, p ∉ Set.range A.one.base) :
    Scheme.Modules.IsFrameOn
      (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier, W))) W := by
  intro V hVW _
  have hres : (A.identityDivisorModule n).presheaf.map (homOfLE hVW).op
      (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier, W))) =
        Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) V (1 : Γ(A.carrier, V)) := by
    have h := ConcreteCategory.congr_hom
      ((Scheme.Modules.Hom.mapPresheaf (A.unitToIdentityDivisor n)).naturality
        (homOfLE hVW).op) (1 : Γ(A.carrier, W))
    change Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) V
      (A.carrier.presheaf.map (homOfLE hVW).op (1 : Γ(A.carrier, W))) =
        (A.identityDivisorModule n).presheaf.map (homOfLE hVW).op
          (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier, W))) at h
    rw [map_one] at h
    exact h.symm
  rw [hres]
  have heq : (fun a : Γ(A.carrier, V) => a •
      Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) V (1 : Γ(A.carrier, V))) =
        Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) V := by
    funext a
    simpa only [smul_eq_mul, mul_one] using!
      (Scheme.Modules.Hom.app_smul (A.unitToIdentityDivisor n) a (1 : Γ(A.carrier, V))).symm
  rw [heq]
  refine ⟨A.unitToIdentityDivisor_app_injective n V, ?_⟩
  intro z
  apply A.identityPrincipalPartsProjection_section_kernel n V z
  exact A.identityPrincipalParts_section_eq_zero_of_disjoint_image V
    (fun p hp => hW p (hVW hp)) n _

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_unit_section_frame_off_identity
