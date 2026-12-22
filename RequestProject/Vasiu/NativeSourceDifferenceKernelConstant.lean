import RequestProject.Vasiu.NativeSourceDifferenceKernelLift

/-! On the actual overlap of two image sections, the kernel-lift ambient map
is the pullback of their literal source-group difference section. -/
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

 theorem sourceImageOverlapDifferenceKernelLift_constant
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (A B : SchemeHomOver (𝟙 S) G.hom) :
    G.sourceImageOverlapDifferenceKernelLift H φ A B ≫ pullback.fst φ.left H.one =
      pullback.fst (A.val ≫ φ.left) (B.val ≫ φ.left) ≫
        (schemeHomOverToOverHom A * (schemeHomOverToOverHom B)⁻¹).left := by
  rw [G.sourceImageOverlapDifferenceKernelLift_fst]
  let t := pullback.fst (A.val ≫ φ.left) (B.val ≫ φ.left)
  let q : Over.mk t ⟶ Over.mk (𝟙 S) := Over.homMk t (by simp)
  have hx : G.sourceImageOverlapLeft H φ A B = q ≫ schemeHomOverToOverHom A := by
    apply Over.OverMorphism.ext
    rfl
  have hy : G.sourceImageOverlapRight H φ A B = q ≫ schemeHomOverToOverHom B := by
    apply Over.OverMorphism.ext
    change pullback.snd (A.val ≫ φ.left) (B.val ≫ φ.left) ≫ B.val =
      pullback.fst (A.val ≫ φ.left) (B.val ≫ φ.left) ≫ B.val
    rw [G.sourceImageOverlap_fst_eq_snd H φ A B]
  rw [hx, hy, ← GrpObj.comp_inv, ← MonObj.comp_mul]
  rfl

 @[reassoc] theorem sourceImageOverlapDifferenceKernelLift_base
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (A B : SchemeHomOver (𝟙 S) G.hom) :
    G.sourceImageOverlapDifferenceKernelLift H φ A B ≫ pullback.snd φ.left H.one =
      pullback.fst (A.val ≫ φ.left) (B.val ≫ φ.left) :=
  G.sourceDifferenceKernelLift_snd H φ _ _ _

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.sourceImageOverlapDifferenceKernelLift_constant
#print axioms VasiuICM.CommGroupSchemeOver.sourceImageOverlapDifferenceKernelLift_base
