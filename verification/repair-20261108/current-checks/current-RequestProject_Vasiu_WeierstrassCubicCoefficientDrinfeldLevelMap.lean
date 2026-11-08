import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldLevelScheme

/-! # The original projection classifies the transported universal basis

This identifies the actual projection of the constructed scheme pullback
comparison with the classifying map on the original intrinsic basis functor.
-/

set_option autoImplicit false
noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
universe u

private theorem inverse_map_univ {R : Type u} [CommRing R]
    {D : LevelModuli.LevelModuliDatum R}
    (P Q : LevelModuli.LevelModuliPackageAbs R D)
    (e : P.B₀ ≃ₐ[R] Q.B₀) (he : D.map e.toAlgHom P.univ = Q.univ) :
    D.map e.symm.toAlgHom Q.univ = P.univ := by
  have hi : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id R P.B₀ := by
    ext x
    exact e.symm_apply_apply x
  rw [← he, ← D.map_comp, hi, D.map_id]

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (W : WeierstrassCurve A) [W.IsElliptic] (n : ℕ) (j₀ : A)

local instance coefficientLevelMap_separated {R : Type u} [CommRing R]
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

/-- Classify the actual transported universal basis in the original level. -/
def coefficientDrinfeldLevelHom :
    letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
    P.B₀ →ₐ[A] Q.B₀ := by
  letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
  exact P.classify (coefficientDrinfeldPointsEquiv W (algebraMap A B) n Q.B₀ Q.univ)

theorem coefficientDrinfeldLevelHom_univ :
    letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
    (projectiveCommGroupScheme W).drinfeldPointMap (R := A) n
      (coefficientDrinfeldLevelHom W n j₀ P Q) P.univ =
        coefficientDrinfeldPointsEquiv W (algebraMap A B) n Q.B₀ Q.univ := by
  letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
  exact P.map_classify _

theorem coefficientDrinfeldLevelAlgEquiv_symm_classify :
    (coefficientDrinfeldLevelAlgEquiv W n j₀ P Q).symm.toAlgHom =
      coefficientDrinfeldTensorClassify (B := B) W n j₀ P Q.univ := by
  apply coefficientDrinfeldTensor_classify_unique (B := B) W n j₀ P Q.univ
  exact inverse_map_univ Q (coefficientDrinfeldTensorPackage (B := B) W n j₀ P)
    (coefficientDrinfeldLevelAlgEquiv W n j₀ P Q)
    (coefficientDrinfeldLevelAlgEquiv_univ W n j₀ P Q)

theorem coefficientDrinfeldLevelHom_toRingHom :
    letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
    (coefficientDrinfeldLevelHom W n j₀ P Q).toRingHom =
      (coefficientDrinfeldLevelAlgEquiv W n j₀ P Q).symm.toRingHom.comp
        (Algebra.TensorProduct.includeRight : P.B₀ →ₐ[A] B ⊗[A] P.B₀).toRingHom := by
  letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
  have hs := congrArg AlgHom.toRingHom
    (coefficientDrinfeldLevelAlgEquiv_symm_classify W n j₀ P Q)
  change (coefficientDrinfeldLevelHom W n j₀ P Q).toRingHom =
    (coefficientDrinfeldLevelAlgEquiv W n j₀ P Q).symm.toAlgHom.toRingHom.comp _
  rw [hs]
  have hc := coefficientDrinfeldTensorClassify_comp_right (B := B) W n j₀ P Q.univ
  exact (congrArg AlgHom.toRingHom hc).symm

/-- The first pullback projection is the original classifying scheme map. -/
@[reassoc] theorem coefficientDrinfeldLevelBaseChangeIso_fst_classify :
    letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
    (coefficientDrinfeldLevelBaseChangeIso W n j₀ P Q).hom ≫
      Limits.pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (coefficientDrinfeldLevelHom W n j₀ P Q).toRingHom) := by
  letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
  rw [coefficientDrinfeldLevelBaseChangeIso_fst, coefficientDrinfeldLevelHom_toRingHom]

end VasiuICM.WeierstrassCubic
