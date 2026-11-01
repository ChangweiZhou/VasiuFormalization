import RequestProject.Reuse.NativeSmoothFpqcDescent
import RequestProject.Crystalline.AbelianSchemeCore

/-! Native smoothness of the SAME structural morphism from its exact literal
faithful affine base change to the original abelian scheme. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  [Module.FaithfullyFlat D R]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of D))
  (A : AbelianSchemeCore (Spec (.of R)))
  (e : pullback f (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier)
  (he : e.inv ≫ pullback.snd _ _ = A.hom)

include A e he
/-- No separatedness or finite-type premise is needed: native fpqc descent
recovers smoothness, including its finite-presentation component. -/
theorem smooth_of_faithful_affine_abelian_baseChange : Smooth f := by
  have hp : Flat (Spec.map (CommRingCat.ofHom (algebraMap D R))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap D R))) :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap D R))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hcomp : Smooth (e.inv ≫ pullback.snd _ _) := by
    rw [he]
    infer_instance
  have hpb : Smooth
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap D R)))) :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) e.inv _).mp hcomp
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap D R)))).flip
    ⟨⟨hp.2,hp.1⟩,inferInstance⟩ hpb

end VasiuICM
#print axioms VasiuICM.smooth_of_faithful_affine_abelian_baseChange
