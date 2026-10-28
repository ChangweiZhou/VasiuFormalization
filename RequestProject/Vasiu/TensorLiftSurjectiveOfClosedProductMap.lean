import RequestProject.Vasiu.AwayMapSurjectiveOfClosedRestriction
import Mathlib.AlgebraicGeometry.Pullbacks

/-! A closed immersion into the ACTUAL affine relative product forces
surjectivity of the literal tensor lift, with exact two projection readbacks. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable {R B C P : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing P]
  [Algebra R B] [Algebra R C] [Algebra R P]

theorem tensorLift_surjective_of_closed_product_map
    (f : B →ₐ[R] P) (g : C →ₐ[R] P)
    (k : Spec (.of P) ⟶ pullback
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R C))))
    (hfst : k ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom f.toRingHom))
    (hsnd : k ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom g.toRingHom))
    [IsClosedImmersion k] :
    Function.Surjective (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)) := by
  let θ : B ⊗[R] C →ₐ[R] P :=
    Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have he : k = Spec.map (CommRingCat.ofHom θ.toRingHom) ≫
      (pullbackSpecIso R B C).inv := by
    apply pullback.hom_ext
    · rw [hfst,Category.assoc,pullbackSpecIso_inv_fst,← Spec.map_comp]
      congr 1
      ext x
      change f x = θ (x ⊗ₜ[R] (1 : C))
      simp [θ]
    · rw [hsnd,Category.assoc,pullbackSpecIso_inv_snd,← Spec.map_comp]
      congr 1
      ext x
      change g x = θ ((1 : B) ⊗ₜ[R] x)
      simp [θ]
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom θ.toRingHom)) := by
    rw [← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _
      (pullbackSpecIso R B C).inv,← he]
    infer_instance
  exact ringHom_surjective_of_spec_closedImmersion θ.toRingHom

end VasiuICM
#print axioms VasiuICM.tensorLift_surjective_of_closed_product_map
