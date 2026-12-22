import RequestProject.Vasiu.OriginalFiniteStageProperSmoothSchemeModel
import RequestProject.Vasiu.CoefficientModelGeometricallyConnected

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original arbitrary-base relative-one abelian scheme has an actual
proper smooth geometrically connected finite noetherian coefficient model.
No noetherian hypothesis is imposed on the ORIGINAL coefficient ring. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem exists_finiteStage_geometricallyConnected_scheme_model
    [SmoothOfRelativeDimension 1 A.hom] :
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
      ∃ D : Subalgebra R0 R, D.FG ∧ IsNoetherianRing D ∧
        ∃ E : Subalgebra D R, E.FG ∧ IsNoetherianRing E ∧
          ∃ X : Scheme.{u}, ∃ p : X ⟶ Spec (.of E),
            IsProper p ∧ SmoothOfRelativeDimension 1 p ∧
            LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ QuasiSeparated p ∧ IsSeparated p ∧
            HasGeometricallyConnectedFibres p ∧
            ∃ e : pullback p (Spec.map (CommRingCat.ofHom (algebraMap E R))) ≅ A.carrier,
              e.inv ≫ pullback.snd _ _ = A.hom := by
  obtain ⟨R0,hR0,hN,D,hD,hDn,E,hE,hEn,X,p,hproper,hsm,hfp,hqc,hqs,hsep,e,he⟩ :=
    A.exists_finiteStage_proper_smooth_relativeOne_scheme_model
  letI := hEn
  letI := hproper
  letI := hsm
  letI := hfp
  letI : Smooth p := SmoothOfRelativeDimension.smooth (n := 1) p
  have hconn : HasGeometricallyConnectedFibres p :=
    coefficientModel_connectedFibres E A p e he
  exact ⟨R0,hR0,hN,D,hD,hDn,E,hE,hEn,X,p,hproper,hsm,hfp,hqc,hqs,hsep,hconn,e,he⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_finiteStage_geometricallyConnected_scheme_model
