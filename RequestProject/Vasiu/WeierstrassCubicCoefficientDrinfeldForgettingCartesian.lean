import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldCartesian
import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldForgettingScheme

/-! # Coefficient change is cartesian for actual finite-level forgetting -/
set_option autoImplicit false
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (W : WeierstrassCurve A) [W.IsElliptic]

local instance coefficientForgettingCartesian_separated {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

local instance coefficientForgettingCartesian_dimension {R : Type u} [CommRing R]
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


/-- Forgetting to the lower basis is preserved by actual coefficient base change. -/
theorem coefficientDrinfeldForgetting_isPullback :
    letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
    letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
    IsPullback
      ((projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldLevelForgetScheme
        (R := B) hm hn hmn (algebraMap A B j₀) Qm Qn)
      (Spec.map (CommRingCat.ofHom (coefficientDrinfeldLevelHom W n j₀ Pn Qn).toRingHom))
      (Spec.map (CommRingCat.ofHom (coefficientDrinfeldLevelHom W m j₀ Pm Qm).toRingHom))
      ((projectiveCommGroupScheme W).drinfeldLevelForgetScheme
        (R := A) hm hn hmn j₀ Pm Pn) := by
  letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
  letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
  apply IsPullback.of_right (h₁₂ := Spec.map (CommRingCat.ofHom (algebraMap B Qm.B₀)))
    (h₂₂ := Spec.map (CommRingCat.ofHom (algebraMap A Pm.B₀)))
    (v₁₃ := Spec.map (CommRingCat.ofHom (algebraMap A B)))
  · simpa only [CommGroupSchemeOver.drinfeldLevelForgetScheme_over] using!
      (coefficientDrinfeldLevel_isPullback W n j₀ Pn Qn).flip
  · exact drinfeldLevelForgetScheme_coefficient W hm hn hmn j₀ Pm Pn Qm Qn
  · exact (coefficientDrinfeldLevel_isPullback W m j₀ Pm Qm).flip

end VasiuICM.WeierstrassCubic
