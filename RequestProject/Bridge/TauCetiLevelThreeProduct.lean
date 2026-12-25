import RequestProject.Bridge.TauCetiLevelThree
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # The level-three scheme is a product

Roadmap step 2. Over a ring `R` in which `3` is a unit, `Spec` of this project's level-three
coordinate ring is the product of `Spec R` with `Spec` of TauCeti's universal level-three ring, and
the parameters of the two families are related by `LevelThreeParameter.Rel`.
-/

noncomputable section

universe u

open TensorProduct CategoryTheory AlgebraicGeometry WeierstrassCurve

namespace VasiuICM.TauCetiBridge

open LevelThreeParameter StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

/-- The classifying ring homomorphism from TauCeti's universal ring to the level-three coordinate
ring exhibits `Spec` of the latter as a product over `Spec R`. -/
theorem exists_classifyingHom (h3 : IsUnit (3 : R)) :
    ∃ φ : ULift.{0} UniversalLevelThree.Ring →+* CoordinateRing R,
      IsNormalForm (φ ⟨UniversalLevelThree.parameter⟩) (φ ⟨UniversalLevelThree.rootOfUnity⟩) ∧
      Rel (bCoord R) (cCoord R) (φ ⟨UniversalLevelThree.parameter⟩)
        (φ ⟨UniversalLevelThree.rootOfUnity⟩) ∧
      ∀ {S : Scheme.{0}} (q : S ⟶ Spec (.of R))
        (f : S ⟶ Spec (.of (ULift.{0} UniversalLevelThree.Ring))),
        ∃! f' : S ⟶ Spec (.of (CoordinateRing R)),
          f' ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) = q ∧
            f' ≫ Spec.map (CommRingCat.ofHom φ) = f := by
  obtain ⟨e, he⟩ := exists_coordinateRingEquiv R h3
  let i : UniversalRing →+* R ⊗[ℤ] UniversalRing :=
    (Algebra.TensorProduct.includeRight : UniversalRing →ₐ[ℤ] R ⊗[ℤ] UniversalRing).toRingHom
  let eU : ULift.{0} UniversalLevelThree.Ring ≃+* UniversalRing := ULift.ringEquiv
  let φ : ULift.{0} UniversalLevelThree.Ring →+* CoordinateRing R :=
    (e.symm.toRingEquiv.toRingHom.comp i).comp eU.toRingHom
  refine ⟨φ, (isNormalForm_tensor R).map e.symm.toRingEquiv.toRingHom, ?_, ?_⟩
  · have h := he.map e.symm.toRingEquiv.toRingHom
    have h₁ : e.symm.toRingEquiv.toRingHom (e (bCoord R)) = bCoord R := e.symm_apply_apply _
    have h₂ : e.symm.toRingEquiv.toRingHom (e (cCoord R)) = cCoord R := e.symm_apply_apply _
    rw [h₁, h₂] at h
    exact h
  · intro S q f
    have hpo : IsPushout (CommRingCat.ofHom (algebraMap ℤ R))
        (CommRingCat.ofHom (Int.castRingHom (ULift.{0} UniversalLevelThree.Ring)))
        (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) (CommRingCat.ofHom φ) := by
      refine (CommRingCat.isPushout_tensorProduct ℤ R UniversalRing).of_iso (Iso.refl _)
        (Iso.refl _) eU.symm.toCommRingCatIso e.symm.toRingEquiv.toCommRingCatIso ?_ ?_ ?_ ?_
      · rfl
      · ext; simp
      · ext x
        exact e.symm.commutes x
      · ext x
        rfl
    have hpb := hpo.op.map Scheme.Spec
    have hw : q ≫ Scheme.Spec.map (CommRingCat.ofHom (algebraMap ℤ R)).op =
        f ≫ Scheme.Spec.map
          (CommRingCat.ofHom (Int.castRingHom (ULift.{0} UniversalLevelThree.Ring))).op :=
      specZIsTerminal.hom_ext _ _
    refine ⟨hpb.flip.lift q f hw, ⟨hpb.flip.lift_fst _ _ _, hpb.flip.lift_snd _ _ _⟩, ?_⟩
    rintro g ⟨h₁, h₂⟩
    exact hpb.flip.hom_ext (h₁.trans (hpb.flip.lift_fst _ _ _).symm)
      (h₂.trans (hpb.flip.lift_snd _ _ _).symm)

end VasiuICM.TauCetiBridge
#print axioms VasiuICM.TauCetiBridge.exists_classifyingHom
