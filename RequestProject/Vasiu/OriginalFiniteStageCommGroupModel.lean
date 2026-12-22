import RequestProject.Vasiu.OriginalFiniteStageSeparatedSmoothQcfpSchemeModel
import RequestProject.Vasiu.OriginalCoefficientCommGroupModelCertificate

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original-only construction of a finite noetherian coefficient model
as a genuine COMMUTATIVE GROUP SCHEME, smooth of relative dimension one,
separated and qcfp. The certificate retains the literal original carrier
comparison and all original operation readbacks. Properness and geometric
connectedness are deliberately NOT asserted. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem exists_finiteStage_smooth_relativeOne_separated_commGroup_model
    [SmoothOfRelativeDimension 1 A.hom] :
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
      ∃ D : Subalgebra R0 R, D.FG ∧ IsNoetherianRing D ∧
        ∃ X0 : Scheme.{u}, ∃ p0 : X0 ⟶ Spec (.of D),
          ∃ e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier,
            ∃ he : e.inv ≫ pullback.snd _ _ = A.hom,
              ∃ j : (FiniteCoefficientIndex D R)ᵒᵖ,
                ∃ O : A.OriginalCoefficientOperationData p0 e he j,
                  ∃ (k : (FiniteCoefficientIndex D R)ᵒᵖ) (h : k ⟶ j),
                    ∃ heq : O.CoefficientSixLawEquations h,
                      O.SmoothSeparatedModelCertificate h heq := by
  obtain ⟨R0,hR0,hN,D,hD,hDn,G0,hfin,haff,p0,hsm,hfp,hqc,hqs,hsep,e,he⟩ :=
    A.exists_finiteStage_separated_smooth_relativeOne_qcfp_scheme_model
  letI := hDn
  letI := hsm
  letI := hfp
  letI := hqc
  letI := hqs
  letI := hsep
  obtain ⟨j,⟨O⟩⟩ := A.exists_original_common_coefficient_operations p0 e he
  obtain ⟨k,h,heq,hfields⟩ := O.exists_coefficient_commGroupOnActualCarrier
  exact ⟨R0,hR0,hN,D,hD,hDn,G0.glued,p0,e,he,j,O,k,h,heq,
    O.smoothSeparatedModelCertificate h heq⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_finiteStage_smooth_relativeOne_separated_commGroup_model
