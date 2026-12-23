import RequestProject.Vasiu.OriginalFiniteStageAbelianSchemeModel
import RequestProject.Vasiu.OriginalCoefficientAbelianPointedComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A simple original-only noetherian abelian-model endpoint. The model is
extracted from the SAME checked coefficient-stage certificate; its canonical
base-change comparison is over the original base and preserves the original
identity. No group operation or group-law data are supplied as hypotheses. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem exists_noetherian_pointed_abelianScheme_relativeOne_model
    [SmoothOfRelativeDimension 1 A.hom] :
    ∃ (B : CommRingCat.{u}) (_ : Algebra B R),
      IsNoetherianRing B ∧
        ∃ A0 : AbelianSchemeCore (Spec B),
          SmoothOfRelativeDimension 1 A0.hom ∧
          let q := Spec.map (CommRingCat.ofHom (algebraMap B R))
          ∃ e : pullback A0.hom q ≅ A.carrier,
            e.inv ≫ pullback.snd _ _ = A.hom ∧
            (pullback.lift (q ≫ A0.one) (𝟙 _)
              (by simp [Category.assoc,A0.one_hom] <;> exact Category.comp_id _)) ≫ e.hom =
                A.one := by
  obtain ⟨R0,hR0,hN,D,hD,hDn,E,hE,hEn,X0,p0,e,he,j,O,k,h,heq,hc,A0,hA0⟩ :=
    A.exists_finiteStage_abelianScheme_relativeOne_model
  have hstage := O.coefficientAbelianSchemeCore_noetherian_relativeOne h heq hc
  refine ⟨(finiteCoefficientRingDiagram E R).obj k.unop,
    ((finiteCoefficientRingCocone E R).ι.app k.unop).hom.toAlgebra, hstage.1,
    O.coefficientAbelianSchemeCore h heq hc, hstage.2, ?_⟩
  exact O.coefficientAbelianSchemeCore_pointed_original_comparison h heq hc

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_noetherian_pointed_abelianScheme_relativeOne_model
