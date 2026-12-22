import RequestProject.Vasiu.OriginalPrincipalPartsAffineLift
import RequestProject.Vasiu.IdentityPrincipalPartsWholePreimage
import RequestProject.Vasiu.IdentityDivisorFieldFinrankDefect

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- On an affine chart containing the whole identity, the class of a divisor
frame cannot vanish if actual global principal parts are nonzero. -/
theorem identityPrincipalPartsProjection_frame_ne_zero
    (n : ℕ) (U : A.carrier.affineOpens)
    (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (η : Γ(A.identityDivisorModule n,U.1))
    (hη : Scheme.Modules.IsFrameOn η U.1)
    (hne : ∃ z : Γ((Scheme.Modules.pushforward A.hom).obj
      (A.identityPrincipalPartsModule n),⊤), z ≠ 0) :
    Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1 η ≠ 0 := by
  intro hzero
  have hlocal (v : Γ(A.identityPrincipalPartsModule n,U.1)) : v = 0 := by
    obtain ⟨s,hs⟩ := A.identityPrincipalPartsProjection_affine_surjective n U.2 v
    have hsurj : Function.Surjective (fun a : Γ(A.carrier,U.1) => a • η) := by
      simpa using! (hη.bijective (W := U.1) le_rfl le_rfl).2
    obtain ⟨a,rfl⟩ := hsurj s
    rw [Scheme.Modules.Hom.app_smul,hzero,smul_zero] at hs
    exact hs.symm
  obtain ⟨z,hz⟩ := hne
  apply hz
  apply (A.identityPrincipalParts_restriction_bijective ⊤ U.1 (by simp) hpre n).1
  rw [map_zero]
  exact hlocal _

/-- Existing actual field PP basis supplies the nonzero global section,
without comparing source/target bases or assuming PP pushforward BC. -/
theorem identityPrincipalPartsProjection_field_frame_ne_zero
    {K : Type u} [Field K] (B : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 B.hom]
    (U : B.carrier.affineOpens) (hpre : B.one ⁻¹ᵁ U.1 = ⊤)
    (η : Γ(B.identityDivisorModule 1,U.1))
    (hη : Scheme.Modules.IsFrameOn η U.1) :
    Scheme.Modules.Hom.app (B.identityPrincipalPartsProjection 1) U.1 η ≠ 0 := by
  obtain ⟨b⟩ := B.identityPrincipalParts_field_global_basis 1
  exact B.identityPrincipalPartsProjection_frame_ne_zero 1 U hpre η hη
    ⟨b (0 : Fin 1),b.ne_zero (0 : Fin 1)⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsProjection_frame_ne_zero
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsProjection_field_frame_ne_zero
