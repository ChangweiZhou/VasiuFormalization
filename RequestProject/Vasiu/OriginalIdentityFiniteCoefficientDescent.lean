import RequestProject.Vasiu.FiniteCoefficientSectionDescent
import RequestProject.Crystalline.AbelianSchemeCore

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The ORIGINAL identity, transported through an actual scheme model,
descends to a genuine finite-stage section. No replacement original section
or section-comparison premise is supplied. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  (A : AbelianSchemeCore (Spec (.of R)))

theorem identity_descends_to_finite_coefficient_stage
    {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of D)) [LocallyOfFinitePresentation p0]
    (e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier)
    (he : e.inv ≫ pullback.snd _ _ = A.hom) :
    ∃ E : Subalgebra D R, E.FG ∧
      ∃ sE : Spec (.of E) ⟶ pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D E))),
        sE ≫ pullback.snd _ _ = 𝟙 _ ∧
        Spec.map (CommRingCat.ofHom E.val.toRingHom) ≫ sE ≫ pullback.fst _ _ =
          A.one ≫ e.inv ≫ pullback.fst _ _ := by
  let a := A.one ≫ e.inv ≫ pullback.fst p0 (Spec.map (CommRingCat.ofHom (algebraMap D R)))
  have ha : a ≫ p0 = Spec.map (CommRingCat.ofHom (algebraMap D R)) := by
    dsimp only [a]
    rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc e.inv,he,
      ← Category.assoc,A.one_hom,Category.id_comp]
  obtain ⟨E,hE,aE,hread,hp⟩ := exists_finite_coefficient_stage_point p0 a ha
  let sE := pullback.lift aE (𝟙 (Spec (.of E))) (by simpa using! hp)
  refine ⟨E,hE,sE,?_,?_⟩
  · exact pullback.lift_snd _ _ _
  · rw [show sE ≫ pullback.fst _ _ = aE from pullback.lift_fst _ _ _]
    exact hread

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identity_descends_to_finite_coefficient_stage
