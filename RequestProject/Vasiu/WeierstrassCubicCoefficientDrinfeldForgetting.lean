import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldLevelMap
import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldLowering
import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleLevel

/-! # Actual coefficient classifying maps preserve finite-level forgetting

The algebra square is proved on the actual universal bases, using naturality
and the established compatibility with lowering of their two sections. -/

set_option autoImplicit false
noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (W : WeierstrassCurve A) [W.IsElliptic]

local instance coefficientForgetting_separated {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

local instance coefficientForgetting_dimension {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    SmoothOfRelativeDimension 1 (projectiveCommGroupScheme U).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension U

variable {m n : ℕ}
variable [Etale ((projectiveCommGroupScheme W).torsion m).hom]
variable [Etale ((projectiveCommGroupScheme W).torsion n).hom]
variable [Etale ((projectiveCommGroupScheme (W.map (algebraMap A B))).torsion m).hom]
variable [Etale ((projectiveCommGroupScheme (W.map (algebraMap A B))).torsion n).hom]
variable (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n) (j₀ : A)
variable (Pm : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) m j₀))
variable (Pn : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) n j₀))
variable (Qm : LevelModuli.LevelModuliPackageAbs B
  ((projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldLevelModuliDatum
    (R := B) m (algebraMap A B j₀)))
variable (Qn : LevelModuli.LevelModuliPackageAbs B
  ((projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldLevelModuliDatum
    (R := B) n (algebraMap A B j₀)))

theorem coefficientDrinfeldLevelHom_forget :
    letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
    letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
    (coefficientDrinfeldTestAlgHom (algebraMap A B)
      (LevelModuli.levelHom Qm Qn
        ((projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldModuliForget
          (R := B) (algebraMap A B j₀) hm hn hmn))).comp
        (coefficientDrinfeldLevelHom W m j₀ Pm Qm) =
      (coefficientDrinfeldLevelHom W n j₀ Pn Qn).comp
        (LevelModuli.levelHom Pm Pn
          ((projectiveCommGroupScheme W).drinfeldModuliForget (R := A) j₀ hm hn hmn)) := by
  letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
  letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
  have hq : (projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldPointMap
      (R := B) m (LevelModuli.levelHom Qm Qn
        ((projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldModuliForget
          (R := B) (algebraMap A B j₀) hm hn hmn)) Qm.univ =
      (projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldPointLower
        (R := B) hm hn hmn Qn.univ :=
    LevelModuli.map_levelHom Qm Qn
      ((projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldModuliForget
        (R := B) (algebraMap A B j₀) hm hn hmn)
  have hp : (projectiveCommGroupScheme W).drinfeldPointMap (R := A) m
      (LevelModuli.levelHom Pm Pn
        ((projectiveCommGroupScheme W).drinfeldModuliForget (R := A) j₀ hm hn hmn))
      Pm.univ = (projectiveCommGroupScheme W).drinfeldPointLower
        (R := A) hm hn hmn Pn.univ :=
    LevelModuli.map_levelHom Pm Pn
      ((projectiveCommGroupScheme W).drinfeldModuliForget (R := A) j₀ hm hn hmn)
  have hmU := coefficientDrinfeldLevelHom_univ W m j₀ Pm Qm
  have hnU := coefficientDrinfeldLevelHom_univ W n j₀ Pn Qn
  apply Pm.algHom_ext
  change (projectiveCommGroupScheme W).drinfeldPointMap (R := A) m _ Pm.univ =
    (projectiveCommGroupScheme W).drinfeldPointMap (R := A) m _ Pm.univ
  rw [CommGroupSchemeOver.drinfeldPointMap_comp,
    CommGroupSchemeOver.drinfeldPointMap_comp, hmU,
    ← coefficientDrinfeldPointsEquiv_map, hq, hp,
    ← CommGroupSchemeOver.drinfeldPointLower_map, hnU]
  exact coefficientDrinfeldPointsEquiv_lower W (algebraMap A B) hm hn hmn Qn.univ

end VasiuICM.WeierstrassCubic
