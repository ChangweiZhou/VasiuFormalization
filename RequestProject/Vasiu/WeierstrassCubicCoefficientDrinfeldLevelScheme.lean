import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldLevelAlgebra
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # The original finite-level scheme under coefficient base change

The actual tensor representing package identifies the original representing
scheme with the scheme-theoretic pullback. Both projection maps are explicit.
-/

set_option autoImplicit false
noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct
universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (W : WeierstrassCurve A) [W.IsElliptic] (n : ℕ) (j₀ : A)

local instance coefficientLevelScheme_separated {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

variable (P : LevelModuli.LevelModuliPackageAbs A
  (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A)
    (projectiveCommGroupScheme W) n j₀))
variable (Q : LevelModuli.LevelModuliPackageAbs B
  (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := B)
    (projectiveCommGroupScheme (W.map (algebraMap A B))) n (algebraMap A B j₀)))

/-- The original level scheme is the spectrum of the actual tensor representing ring. -/
def coefficientDrinfeldLevelTensorIso :
    Spec (CommRingCat.of Q.B₀) ≅ Spec (CommRingCat.of (B ⊗[A] P.B₀)) :=
  Scheme.Spec.mapIso
    (coefficientDrinfeldLevelAlgEquiv W n j₀ P Q).symm.toRingEquiv.toCommRingCatIso.op

@[reassoc] theorem coefficientDrinfeldLevelTensorIso_over :
    (coefficientDrinfeldLevelTensorIso W n j₀ P Q).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] P.B₀))) =
        Spec.map (CommRingCat.ofHom (algebraMap B Q.B₀)) :=
  CommGroupSchemeOver.algebraSpecMap_over (R := B)
    (coefficientDrinfeldLevelAlgEquiv W n j₀ P Q).symm.toAlgHom

/-- The constructed finite-level comparison with the scheme-theoretic pullback. -/
def coefficientDrinfeldLevelBaseChangeIso :
    Spec (CommRingCat.of Q.B₀) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap A P.B₀)))
        (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  coefficientDrinfeldLevelTensorIso W n j₀ P Q ≪≫
    (pullbackSpecIso A B P.B₀).symm ≪≫ pullbackSymmetry _ _

@[reassoc] theorem coefficientDrinfeldLevelBaseChangeIso_over :
    (coefficientDrinfeldLevelBaseChangeIso W n j₀ P Q).hom ≫
      pullback.snd _ _ = Spec.map (CommRingCat.ofHom (algebraMap B Q.B₀)) := by
  simp only [coefficientDrinfeldLevelBaseChangeIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst']
  exact coefficientDrinfeldLevelTensorIso_over W n j₀ P Q

/-- The original projection is the right tensor inclusion followed by classification. -/
@[reassoc] theorem coefficientDrinfeldLevelBaseChangeIso_fst :
    (coefficientDrinfeldLevelBaseChangeIso W n j₀ P Q).hom ≫
      pullback.fst _ _ =
    Spec.map (CommRingCat.ofHom
      ((coefficientDrinfeldLevelAlgEquiv W n j₀ P Q).symm.toRingHom.comp
        (Algebra.TensorProduct.includeRight : P.B₀ →ₐ[A] B ⊗[A] P.B₀).toRingHom)) := by
  simp only [coefficientDrinfeldLevelBaseChangeIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSpecIso_inv_snd]
  change Spec.map (CommRingCat.ofHom
      (coefficientDrinfeldLevelAlgEquiv W n j₀ P Q).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : P.B₀ →ₐ[A] B ⊗[A] P.B₀).toRingHom) = _
  rw [← Spec.map_comp]
  rfl

end VasiuICM.WeierstrassCubic
