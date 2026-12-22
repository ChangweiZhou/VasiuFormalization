import RequestProject.Reuse.AnthropicModuleFrames

/-! # A section basis of a framed module is a sheaf frame

On an open where a module already has a frame, a basis of its global
sections differs from that frame by a unit. It is therefore a frame on
every subopen, not merely a generator of the global section module.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}

theorem isFrameOn_smul_of_isUnit {η : Γ(M, U)}
    (hη : Scheme.Modules.IsFrameOn η U)
    {a : Γ(X, U)} (ha : IsUnit a) : Scheme.Modules.IsFrameOn (a • η) U := by
  intro W hWU hW
  simp only [Scheme.Modules.map_smul]
  have hb := IsUnit.isUnit_iff_mulRight_bijective.mp
    (ha.map (X.presheaf.map (homOfLE hWU).op).hom)
  simpa only [Function.comp_def, mul_smul] using! (hη hWU hW).comp hb

/-- A linear basis of sections is a genuine frame when an existing frame
has already been constructed on that open. -/
theorem isFrameOn_linearEquiv_one
    (e : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(M, U))
    (hframe : ∃ η : Γ(M, U), Scheme.Modules.IsFrameOn η U) :
    Scheme.Modules.IsFrameOn (e 1) U := by
  obtain ⟨η, hη⟩ := hframe
  have hηbij : Function.Bijective (fun a : Γ(X, U) => a • η) := by
    simpa using! hη.bijective (W := U) le_rfl le_rfl
  obtain ⟨a, ha⟩ := hηbij.2 (e 1)
  change a • η = e 1 at ha
  obtain ⟨b, hb⟩ := e.surjective η
  have he (c : Γ(X, U)) : e c = c • e 1 := by
    simpa only [smul_eq_mul, mul_one] using! e.map_smul c (1 : Γ(X, U))
  have hba : b * a = 1 := hηbij.1 (by
    calc
      (b * a) • η = b • (a • η) := mul_smul _ _ _
      _ = b • e 1 := by rw [ha]
      _ = e b := (he b).symm
      _ = η := hb
      _ = (1 : Γ(X, U)) • η := (one_smul _ _).symm)
  have hau : IsUnit a := isUnit_iff_exists_inv'.mpr ⟨b, hba⟩
  rw [← ha]
  exact isFrameOn_smul_of_isUnit hη hau

end VasiuICM

#print axioms VasiuICM.isFrameOn_smul_of_isUnit
#print axioms VasiuICM.isFrameOn_linearEquiv_one
