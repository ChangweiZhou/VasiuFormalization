import RequestProject.Vasiu.OriginalFiniteStageProperCommGroupModel
import RequestProject.Vasiu.OriginalCoefficientAbelianModelCertificate
import RequestProject.Vasiu.CoefficientModelGeometricallyConnected

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! ORIGINAL-ONLY descent to an actual finite-stage abelian-scheme core.
The coefficient group is the previously constructed same-carrier group with
all six laws produced at one common stage. Geometric connectedness is now
proved for the actual proper coefficient model, not supplied as a premise.
The complete original carrier and three-operation readbacks remain in the
retained model certificate. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem exists_finiteStage_abelianScheme_relativeOne_model
    [SmoothOfRelativeDimension 1 A.hom] :
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
      ∃ D : Subalgebra R0 R, D.FG ∧ IsNoetherianRing D ∧
        ∃ E : Subalgebra D R, E.FG ∧ IsNoetherianRing E ∧
          ∃ X0 : Scheme.{u}, ∃ p0 : X0 ⟶ Spec (.of E),
            ∃ e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap E R))) ≅ A.carrier,
              ∃ he : e.inv ≫ pullback.snd _ _ = A.hom,
                ∃ j : (FiniteCoefficientIndex E R)ᵒᵖ,
                  ∃ O : A.OriginalCoefficientOperationData p0 e he j,
                    ∃ (k : (FiniteCoefficientIndex E R)ᵒᵖ) (h : k ⟶ j),
                      ∃ heq : O.CoefficientSixLawEquations h,
                        ∃ hc : O.AbelianModelCertificate h heq,
                          ∃ A0 : AbelianSchemeCore ((finiteCoefficientSpecDiagram E R).obj k),
                            A0.toCommGroupSchemeOver = O.coefficientCommGroupOfSixLaws h heq := by
  obtain ⟨R0,hR0,hN,D,hD,hDn,E,hE,hEn,X0,p0,hproper,hsm,hfp,hqc,hqs,hsep,e,he⟩ :=
    A.exists_finiteStage_proper_smooth_relativeOne_scheme_model
  letI := hEn
  letI := hproper
  letI := hsm
  letI : Smooth p0 := SmoothOfRelativeDimension.smooth (n := 1) p0
  letI := hfp
  letI := hqc
  letI := hqs
  letI := hsep
  have hconn : HasGeometricallyConnectedFibres p0 :=
    coefficientModel_connectedFibres E A p0 e he
  obtain ⟨j,⟨O⟩⟩ := A.exists_original_common_coefficient_operations p0 e he
  obtain ⟨k,h,heq,hfields⟩ := O.exists_coefficient_commGroupOnActualCarrier
  let hc := O.abelianModelCertificate h heq hconn
  exact ⟨R0,hR0,hN,D,hD,hDn,E,hE,hEn,X0,p0,e,he,j,O,k,h,heq,hc,
    O.coefficientAbelianSchemeCore h heq hc,rfl⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_finiteStage_abelianScheme_relativeOne_model
