import RequestProject.Vasiu.CyclicThreeTargetTorsionLabels

/-! Equality of actual native homomorphism images produces a morphism to its
literal scheme kernel. The specialized receiver uses the actual scheme
pullback of two image sections, not equality of field-valued points. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

 theorem sourceDifference_image_one (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    {U : Over S} (x y : U ⟶ G.overObj) (hxy : x ≫ φ = y ≫ φ) :
    (x * y⁻¹) ≫ φ = 1 := by
  rw [MonObj.mul_comp, GrpObj.inv_comp, hxy, mul_inv_cancel]

 def sourceDifferenceKernelLift (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    {U : Over S} (x y : U ⟶ G.overObj) (hxy : x ≫ φ = y ≫ φ) :
    U.left ⟶ pullback φ.left H.one :=
  pullback.lift (x * y⁻¹).left U.hom (by
    have hh := congrArg (fun f : U ⟶ H.overObj => f.left)
      (G.sourceDifference_image_one H φ x y hxy)
    exact hh)

 @[reassoc] theorem sourceDifferenceKernelLift_fst
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    {U : Over S} (x y : U ⟶ G.overObj) (hxy : x ≫ φ = y ≫ φ) :
    G.sourceDifferenceKernelLift H φ x y hxy ≫ pullback.fst φ.left H.one =
      (x * y⁻¹).left := pullback.lift_fst _ _ _

 @[reassoc] theorem sourceDifferenceKernelLift_snd
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    {U : Over S} (x y : U ⟶ G.overObj) (hxy : x ≫ φ = y ≫ φ) :
    G.sourceDifferenceKernelLift H φ x y hxy ≫ pullback.snd φ.left H.one =
      U.hom := pullback.lift_snd _ _ _

 theorem sourceImageOverlap_fst_eq_snd (φ : G.overObj ⟶ H.overObj)
    (A B : SchemeHomOver (𝟙 S) G.hom) :
    pullback.fst (A.val ≫ φ.left) (B.val ≫ φ.left) =
      pullback.snd (A.val ≫ φ.left) (B.val ≫ φ.left) := by
  have hh := congrArg (fun f => f ≫ H.hom)
    (pullback.condition (f := A.val ≫ φ.left) (g := B.val ≫ φ.left))
  have hφ : φ.left ≫ H.hom = G.hom := φ.w
  simpa only [Category.assoc, hφ, A.property, B.property, Category.comp_id] using! hh

 def sourceImageOverlapLeft (φ : G.overObj ⟶ H.overObj)
    (A B : SchemeHomOver (𝟙 S) G.hom) :
    Over.mk (pullback.fst (A.val ≫ φ.left) (B.val ≫ φ.left)) ⟶ G.overObj :=
  Over.homMk (pullback.fst (A.val ≫ φ.left) (B.val ≫ φ.left) ≫ A.val)
    (by
      change (pullback.fst (A.val ≫ φ.left) (B.val ≫ φ.left) ≫ A.val) ≫ G.hom =
        pullback.fst (A.val ≫ φ.left) (B.val ≫ φ.left)
      rw [Category.assoc, A.property, Category.comp_id])

 def sourceImageOverlapRight (φ : G.overObj ⟶ H.overObj)
    (A B : SchemeHomOver (𝟙 S) G.hom) :
    Over.mk (pullback.fst (A.val ≫ φ.left) (B.val ≫ φ.left)) ⟶ G.overObj :=
  Over.homMk (pullback.snd (A.val ≫ φ.left) (B.val ≫ φ.left) ≫ B.val)
    (by
      change (pullback.snd (A.val ≫ φ.left) (B.val ≫ φ.left) ≫ B.val) ≫ G.hom =
        pullback.fst (A.val ≫ φ.left) (B.val ≫ φ.left)
      rw [Category.assoc, B.property, Category.comp_id,
      G.sourceImageOverlap_fst_eq_snd H φ A B])

 theorem sourceImageOverlap_images_eq (φ : G.overObj ⟶ H.overObj)
    (A B : SchemeHomOver (𝟙 S) G.hom) :
    G.sourceImageOverlapLeft H φ A B ≫ φ =
      G.sourceImageOverlapRight H φ A B ≫ φ := by
  apply Over.OverMorphism.ext
  change (pullback.fst (A.val ≫ φ.left) (B.val ≫ φ.left) ≫ A.val) ≫ φ.left =
    (pullback.snd (A.val ≫ φ.left) (B.val ≫ φ.left) ≫ B.val) ≫ φ.left
  simpa only [Category.assoc] using!
    (pullback.condition (f := A.val ≫ φ.left) (g := B.val ≫ φ.left))

 def sourceImageOverlapDifferenceKernelLift (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (A B : SchemeHomOver (𝟙 S) G.hom) :
    pullback (A.val ≫ φ.left) (B.val ≫ φ.left) ⟶ pullback φ.left H.one :=
  G.sourceDifferenceKernelLift H φ (G.sourceImageOverlapLeft H φ A B)
    (G.sourceImageOverlapRight H φ A B) (G.sourceImageOverlap_images_eq H φ A B)

 @[reassoc] theorem sourceImageOverlapDifferenceKernelLift_fst
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (A B : SchemeHomOver (𝟙 S) G.hom) :
    G.sourceImageOverlapDifferenceKernelLift H φ A B ≫ pullback.fst φ.left H.one =
      (G.sourceImageOverlapLeft H φ A B * (G.sourceImageOverlapRight H φ A B)⁻¹).left :=
  G.sourceDifferenceKernelLift_fst H φ _ _ _

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.sourceDifference_image_one
#print axioms VasiuICM.CommGroupSchemeOver.sourceImageOverlap_images_eq
#print axioms VasiuICM.CommGroupSchemeOver.sourceImageOverlapDifferenceKernelLift_fst
