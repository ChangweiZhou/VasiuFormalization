import RequestProject.Vasiu.OriginalFiniteStageSeparatedSmoothQcfpSchemeModel
import RequestProject.Vasiu.OriginalIdentityFiniteCoefficientDescent
import RequestProject.Vasiu.PointedIteratedPullbackComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! An original-only noetherian separated smooth relative-one qcfp model carrying the
actual descended identity section, with literal pointed base-change readback.
Neither properness nor group operations at the stage are asserted. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem exists_finiteStage_pointed_separated_smooth_relativeOne_qcfp_scheme_model
    [SmoothOfRelativeDimension 1 A.hom] :
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
      ∃ D : Subalgebra R0 R, D.FG ∧ IsNoetherianRing D ∧
        ∃ E : Subalgebra D R, E.FG ∧ IsNoetherianRing E ∧
          ∃ X : Scheme.{u}, ∃ p : X ⟶ Spec (.of E),
            SmoothOfRelativeDimension 1 p ∧ LocallyOfFinitePresentation p ∧
            QuasiCompact p ∧ QuasiSeparated p ∧ IsSeparated p ∧
            ∃ s : Spec (.of E) ⟶ X, ∃ hs : s ≫ p = 𝟙 _,
              ∃ e : pullback p (Spec.map (CommRingCat.ofHom (algebraMap E R))) ≅ A.carrier,
                e.inv ≫ pullback.snd _ _ = A.hom ∧
                (pullback.lift
                  (Spec.map (CommRingCat.ofHom (algebraMap E R)) ≫ s) (𝟙 _)
                  (by simp [Category.assoc,hs])) ≫ e.hom = A.one := by
  obtain ⟨R0,hR0,hN,D,hD,hDn,G,hfin,haff,p0,hsm,hfp,hqc,hqs,hsep,e,he⟩ :=
    A.exists_finiteStage_separated_smooth_relativeOne_qcfp_scheme_model
  letI := hDn
  letI := hfp
  letI := hqc
  letI := hqs
  letI := hsep
  obtain ⟨E,hE,sE,hsE,hread⟩ := A.identity_descends_to_finite_coefficient_stage p0 e he
  let g : Spec (.of E) ⟶ Spec (.of D) := Spec.map (CommRingCat.ofHom (algebraMap D E))
  let q : Spec (.of R) ⟶ Spec (.of E) := Spec.map (CommRingCat.ofHom (algebraMap E R))
  let k : Spec (.of R) ⟶ Spec (.of D) := Spec.map (CommRingCat.ofHom (algebraMap D R))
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
  have hsEg : sE ≫ pullback.snd p0 g = 𝟙 _ := hsE
  have hpoint : (pullback.lift (q ≫ sE) (𝟙 _) (by simp [Category.assoc,hsEg])) ≫ eE.hom = A.one :=
    iteratedPullbackComparison_pointed p0 g q k hk e A.hom he A.one A.one_hom sE hsE hread
  letI := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
  have hsmE : SmoothOfRelativeDimension 1 (pullback.snd p0 g) :=
    MorphismProperty.pullback_snd _ _ hsm
  refine ⟨R0,hR0,hN,D,hD,hDn,E,hE,isNoetherianRing_of_fg hE,
    pullback p0 g,pullback.snd p0 g,hsmE,inferInstance,inferInstance,inferInstance,inferInstance,
    sE,hsE,eE,heE,hpoint⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_finiteStage_pointed_separated_smooth_relativeOne_qcfp_scheme_model
