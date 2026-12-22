import RequestProject.Vasiu.FiniteCoefficientMorphismDescent
import RequestProject.Vasiu.OriginalProductBaseChangeComparison
import RequestProject.Crystalline.AbelianSchemeCore

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The SAME original multiplication descends to an actual multiplication
on a finite coefficient base change. No group equations are asserted here. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  (A : AbelianSchemeCore (Spec (.of R)))

theorem multiplication_descends_to_finite_coefficient_stage
    {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of D))
    [QuasiCompact p0] [QuasiSeparated p0] [LocallyOfFinitePresentation p0]
    (e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier)
    (he : e.inv ≫ pullback.snd _ _ = A.hom) :
    ∃ E : Subalgebra D R, ∃ hE : E.FG,
      ∃ mulE : pullback
          (pullback.snd p0 (Spec.map (CommRingCat.ofHom (algebraMap D E))))
          (pullback.snd p0 (Spec.map (CommRingCat.ofHom (algebraMap D E)))) ⟶
        pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D E))),
        mulE ≫ pullback.snd _ _ = pullback.fst _ _ ≫ pullback.snd _ _ ∧
        finiteCoefficientBaseChangeProjection (pullback.fst p0 p0 ≫ p0) (op ⟨E,hE⟩) ≫
          (relativeProductBaseChangeIso p0
            (Spec.map (CommRingCat.ofHom (algebraMap D E)))).hom ≫
          mulE ≫ pullback.fst _ _ =
          (originalProductBaseChangeComparison p0
            (Spec.map (CommRingCat.ofHom (algebraMap D R))) A.hom e he).hom ≫
            A.mul ≫ e.inv ≫ pullback.fst _ _ := by
  let β := Spec.map (CommRingCat.ofHom (algebraMap D R))
  let p2 := pullback.fst p0 p0 ≫ p0
  let e2 := originalProductBaseChangeComparison p0 β A.hom e he
  let a := e2.hom ≫ A.mul ≫ e.inv ≫ pullback.fst p0 β
  have ha : a ≫ p0 = pullback.fst p2 β ≫ p2 := by
    calc
      a ≫ p0 = e2.hom ≫ A.mul ≫ e.inv ≫ pullback.snd p0 β ≫ β := by
        simp only [a,Category.assoc,pullback.condition]
      _ = e2.hom ≫ A.mul ≫ A.hom ≫ β := by rw [← Category.assoc e.inv,he]
      _ = e2.hom ≫ pullback.fst A.hom A.hom ≫ A.hom ≫ β := by
        rw [← Category.assoc A.mul,A.mul_hom,Category.assoc]
      _ = pullback.snd p2 β ≫ β := by
        simpa only [Category.assoc] using! congrArg (fun z => z ≫ β)
          (originalProductBaseChangeComparison_hom_structure p0 β A.hom e he)
      _ = pullback.fst p2 β ≫ p2 := pullback.condition.symm
  obtain ⟨E,hE,aE,hread,hp⟩ := exists_finite_coefficient_stage_morphism p2 p0 a ha
  let βE := Spec.map (CommRingCat.ofHom (algebraMap D E))
  let lE : pullback p2 βE ⟶ pullback p0 βE :=
    pullback.lift aE (pullback.snd _ _) (hp.trans pullback.condition)
  let eE := relativeProductBaseChangeIso p0 βE
  let mulE := eE.inv ≫ lE
  refine ⟨E,hE,mulE,?_,?_⟩
  · change eE.inv ≫ lE ≫ pullback.snd p0 βE = _
    rw [show lE ≫ pullback.snd p0 βE = pullback.snd p2 βE from pullback.lift_snd ..]
    apply (cancel_epi eE.hom).mp
    simp only [← Category.assoc,eE.hom_inv_id,Category.id_comp]
    simpa only [Category.assoc] using!
      (relativeProductBaseChangeIso_hom_fst_snd p0 βE).symm
  · change finiteCoefficientBaseChangeProjection p2 (op ⟨E,hE⟩) ≫
      eE.hom ≫ (eE.inv ≫ lE) ≫ pullback.fst p0 βE = a
    simp only [← Category.assoc,eE.hom_inv_id,Category.comp_id]
    rw [Category.assoc,show lE ≫ pullback.fst p0 βE = aE from pullback.lift_fst ..]
    exact hread

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.multiplication_descends_to_finite_coefficient_stage
