import RequestProject.Vasiu.OriginalFiniteStageSeparatedSmoothQcfpSchemeModel
import RequestProject.Vasiu.NoetherianModelEventuallyProper
import RequestProject.Vasiu.PointedIteratedPullbackComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! An original-only proper smooth relative-one finite noetherian stage,
with the literal original carrier comparison. Geometric connectedness and
an AbelianSchemeCore structure on the stage are not asserted. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem exists_finiteStage_proper_smooth_relativeOne_scheme_model
    [SmoothOfRelativeDimension 1 A.hom] :
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
      ∃ D : Subalgebra R0 R, D.FG ∧ IsNoetherianRing D ∧
        ∃ E : Subalgebra D R, E.FG ∧ IsNoetherianRing E ∧
          ∃ X : Scheme.{u}, ∃ p : X ⟶ Spec (.of E),
            IsProper p ∧ SmoothOfRelativeDimension 1 p ∧
            LocallyOfFinitePresentation p ∧ QuasiCompact p ∧ QuasiSeparated p ∧ IsSeparated p ∧
            ∃ e : pullback p (Spec.map (CommRingCat.ofHom (algebraMap E R))) ≅ A.carrier,
              e.inv ≫ pullback.snd _ _ = A.hom := by
  obtain ⟨R0,hR0,hN,D,hD,hDn,G,hfin,haff,p0,hsm,hfp,hqc,hqs,hsep,e,he⟩ :=
    A.exists_finiteStage_separated_smooth_relativeOne_qcfp_scheme_model
  letI := hDn
  letI := hfp
  letI := hqc
  letI := hqs
  letI := hsep
  let k : Spec (.of R) ⟶ Spec (.of D) := Spec.map (CommRingCat.ofHom (algebraMap D R))
  have hpR : pullback.snd p0 k = e.hom ≫ A.hom := by
    rw [← he,← Category.assoc,e.hom_inv_id,Category.id_comp]
  letI : IsProper (pullback.snd p0 k) := by rw [hpR]; infer_instance
  obtain ⟨E,_,hE,hproper⟩ := noetherian_model_eventually_proper p0 (⊥ : Subalgebra D R) Subalgebra.fg_bot
  let g : Spec (.of E) ⟶ Spec (.of D) := Spec.map (CommRingCat.ofHom (algebraMap D E))
  let q : Spec (.of R) ⟶ Spec (.of E) := Spec.map (CommRingCat.ofHom (algebraMap E R))
  have hk : q ≫ g = k := by
    dsimp only [q,g,k]
    rw [← Spec.map_comp]
    congr 1
  let j := iteratedPullbackComparison p0 g q k hk
  let eE := j ≪≫ e
  have hj : j.inv ≫ pullback.snd (pullback.snd p0 g) q = pullback.snd p0 k := by
    rw [← iteratedPullbackComparison_hom_snd p0 g q k hk]
    exact j.inv_hom_id_assoc _
  have heE : eE.inv ≫ pullback.snd _ _ = A.hom := by
    change (e.inv ≫ j.inv) ≫ _ = _
    rw [Category.assoc,hj]
    exact he
  letI := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
  have hsmE : SmoothOfRelativeDimension 1 (pullback.snd p0 g) :=
    MorphismProperty.pullback_snd _ _ hsm
  exact ⟨R0,hR0,hN,D,hD,hDn,E,hE,isNoetherianRing_of_fg hE,
    pullback p0 g,pullback.snd p0 g,hproper,hsmE,inferInstance,inferInstance,
    inferInstance,inferInstance,eE,heE⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_finiteStage_proper_smooth_relativeOne_scheme_model
