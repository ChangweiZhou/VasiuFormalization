import RequestProject.Vasiu.FiniteCoefficientMorphismDescent
import RequestProject.Crystalline.AbelianSchemeCore

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The ACTUAL original inversion descends to a finite coefficient stage
endomorphism over its base. Group equations at that stage are not asserted. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  (A : AbelianSchemeCore (Spec (.of R)))

theorem inverse_descends_to_finite_coefficient_stage
    {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of D))
    [QuasiCompact p0] [QuasiSeparated p0] [LocallyOfFinitePresentation p0]
    (e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier)
    (he : e.inv ≫ pullback.snd _ _ = A.hom) :
    ∃ E : Subalgebra D R, ∃ hE : E.FG,
      ∃ invE : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D E))) ⟶
        pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D E))),
        invE ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        finiteCoefficientBaseChangeProjection p0 (op ⟨E,hE⟩) ≫ invE ≫ pullback.fst _ _ =
          e.hom ≫ A.inv ≫ e.inv ≫ pullback.fst _ _ := by
  have heh : e.hom ≫ A.hom = pullback.snd _ _ := by
    rw [← he,← Category.assoc,e.hom_inv_id,Category.id_comp]
  let a := e.hom ≫ A.inv ≫ e.inv ≫
    pullback.fst p0 (Spec.map (CommRingCat.ofHom (algebraMap D R)))
  have ha : a ≫ p0 = pullback.fst p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≫ p0 := by
    simp only [a,Category.assoc]
    rw [pullback.condition,← Category.assoc e.inv,he,← Category.assoc A.inv,A.inv_hom,
      ← Category.assoc e.hom,heh]
  obtain ⟨E,hE,aE,hread,hp⟩ := exists_finite_coefficient_stage_morphism p0 p0 a ha
  let invE := pullback.lift aE
    (pullback.snd p0 (Spec.map (CommRingCat.ofHom (algebraMap D E))))
    (hp.trans pullback.condition)
  refine ⟨E,hE,invE,?_,?_⟩
  · exact pullback.lift_snd _ _ _
  · rw [show invE ≫ pullback.fst _ _ = aE from pullback.lift_fst _ _ _]
    exact hread

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.inverse_descends_to_finite_coefficient_stage
