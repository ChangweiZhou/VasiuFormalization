import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldLevelMap

/-! # The actual coefficient projection respects every classifying point -/
set_option autoImplicit false
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (W : WeierstrassCurve A) [W.IsElliptic] (n : ℕ) (j₀ : A)

local instance coefficientClassifying_separated {R : Type u} [CommRing R]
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


theorem coefficientDrinfeldLevelHom_classify
    {C : Type u} [CommRing C] [Algebra B C]
    (x : (projectiveCommGroupScheme (W.map (algebraMap A B))).DrinfeldPoints (R := B) n C) :
    letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
    letI : Algebra A C := ((algebraMap B C).comp (algebraMap A B)).toAlgebra
    (coefficientDrinfeldTestAlgHom (algebraMap A B) (Q.classify x)).comp
        (coefficientDrinfeldLevelHom W n j₀ P Q) =
      P.classify (coefficientDrinfeldPointsEquiv W (algebraMap A B) n C x) := by
  letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
  letI : Algebra A C := ((algebraMap B C).comp (algebraMap A B)).toAlgebra
  apply P.algHom_ext
  change (projectiveCommGroupScheme W).drinfeldPointMap (R := A) n _ P.univ =
    (projectiveCommGroupScheme W).drinfeldPointMap (R := A) n _ P.univ
  rw [CommGroupSchemeOver.drinfeldPointMap_comp, coefficientDrinfeldLevelHom_univ,
    ← coefficientDrinfeldPointsEquiv_map]
  have hQ : (projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldPointMap
      (R := B) n (Q.classify x) Q.univ = x := Q.map_classify x
  rw [hQ]
  exact (P.map_classify _).symm

end VasiuICM.WeierstrassCubic
