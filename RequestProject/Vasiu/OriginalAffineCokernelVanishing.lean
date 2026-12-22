import RequestProject.Vasiu.OriginalAffineFrameSectionQuotient

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! # An affine cokernel vanishes when the unit maps to a genuine frame -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM

theorem originalAffineCokernel_section_eq_zero_of_frame_image
    {X : Scheme.{u}} {M : X.Modules}
    (φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (U : X.affineOpens) (η : Γ(M, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1)
    (hφ : Scheme.Modules.Hom.app φ U.1 (1 : Γ(X, U.1)) = η)
    (z : Γ(cokernel φ, U.1)) : z = 0 := by
  obtain ⟨v, rfl⟩ := originalAffineFrame_cokernel_app_surjective φ U η hη z
  obtain ⟨a, ha⟩ := (Scheme.Modules.frameSelfEquiv η hη).surjective v
  have hav : Scheme.Modules.Hom.app φ U.1 a = v := by
    have h := Scheme.Modules.Hom.app_smul φ a (1 : Γ(X, U.1))
    simp only [smul_eq_mul, mul_one, hφ] at h
    exact h.trans ha
  rw [← hav]
  have hz := ConcreteCategory.congr_hom
    (congrArg (fun f => Scheme.Modules.Hom.app f U.1) (cokernel.condition φ)) a
  simpa only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply,
    Scheme.Modules.Hom.zero_app] using! hz

end VasiuICM

#print axioms VasiuICM.originalAffineCokernel_section_eq_zero_of_frame_image
