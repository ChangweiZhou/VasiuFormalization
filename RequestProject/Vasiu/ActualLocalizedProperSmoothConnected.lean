import RequestProject.Vasiu.ActualLocalizedSchemeModel
import RequestProject.Vasiu.ActualLocalizedFaithfullyFlat
import RequestProject.Reuse.FaithfulAffineBaseProperness
import RequestProject.Reuse.FaithfulAffineBaseSmoothness
import RequestProject.Reuse.FaithfulAffineBaseConnected

/-! A proper, native smooth, geometrically connected model on one actual
localized stage. The atlas, stage, morphism and literal pullback comparison
are identical for all three properties. No descended group structure,
multiple-principal gluing, extension across the remaining open, or purity
is asserted here. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve

theorem exists_actualLocalized_properSmoothConnectedSchemeModel
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (s : actualStageRing R i)
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s)))) :
    ∃ P : ProducedLocalizedFiniteAtlas R i s A,
      ∃ (X : Scheme)
        (f : X ⟶ Spec (.of (actualLocalizedLaterRing R i s P.model.modelStage P.model.refinement)))
        (e : pullback f (Spec.map (CommRingCat.ofHom
          (actualLocalizedLaterToFull R i s P.model.modelStage P.model.refinement))) ≅ A.carrier),
        IsProper f ∧ Smooth f ∧ HasGeometricallyConnectedFibres f ∧
        LocallyOfFinitePresentation f ∧ QuasiCompact f ∧ QuasiSeparated f ∧
        e.inv ≫ pullback.snd _ _ = A.hom := by
  obtain ⟨P⟩ := nonempty_producedLocalizedFiniteAtlas R i s A
  letI := actualLocalizedLaterFullAlgebra R i s P.model.modelStage P.model.refinement
  letI : Module.FaithfullyFlat
      (actualLocalizedLaterRing R i s P.model.modelStage P.model.refinement)
      (actualLocalizedFullRing R i s) :=
    actualLocalizedLaterFull_faithfullyFlat R i s P.model.modelStage P.model.refinement
  obtain ⟨X,f,e,hsep,hfp,hqc,hqs,he⟩ :=
    exists_actualLocalized_schemeModel_of_faithful R i s A P inferInstance
  letI : IsSeparated f := hsep
  letI : LocallyOfFinitePresentation f := hfp
  exact ⟨P,X,f,e,proper_of_faithful_affine_abelian_baseChange f A e he,
    smooth_of_faithful_affine_abelian_baseChange f A e he,
    geometricallyConnected_of_faithful_affine_abelian_baseChange f A e he,
    hfp,hqc,hqs,he⟩

end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.exists_actualLocalized_properSmoothConnectedSchemeModel
