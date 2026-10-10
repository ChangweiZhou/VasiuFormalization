import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldCompatibleLevel
import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleTower

/-! # Actual coefficient comparison commutes with nested marked levels -/
set_option autoImplicit false
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (W : WeierstrassCurve A) [W.IsElliptic]

local instance coefficientCompatibleTransitions_separated {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

local instance coefficientCompatibleTransitions_dimension {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    SmoothOfRelativeDimension 1 (projectiveCommGroupScheme U).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension U

variable {r m n : ℕ}
variable [Etale ((projectiveCommGroupScheme W).torsion m).hom]
variable [Etale ((projectiveCommGroupScheme W).torsion n).hom]
variable [Etale ((projectiveCommGroupScheme (W.map (algebraMap A B))).torsion m).hom]
variable [Etale ((projectiveCommGroupScheme (W.map (algebraMap A B))).torsion n).hom]
variable [Etale ((projectiveCommGroupScheme W).torsion r).hom]
variable [Etale ((projectiveCommGroupScheme (W.map (algebraMap A B))).torsion r).hom]
variable (hr : 2 ≤ r) (hrm : r ∣ m) (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n) (j₀ : A)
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

variable (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := A) r A)

variable (Pr : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) r j₀))
variable (Qr : LevelModuli.LevelModuliPackageAbs B
  ((projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldLevelModuliDatum
    (R := B) r (algebraMap A B j₀)))

@[reassoc] theorem drinfeldCompatibleLevelTransition_coefficient :
    letI : Algebra A Qr.B₀ := ((algebraMap B Qr.B₀).comp (algebraMap A B)).toAlgebra
    letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
    letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
    (projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldCompatibleLevelTransition
      (R := B) hr hm hn hrm hmn (coefficientDrinfeldBaseMarking W (algebraMap A B) r b)
      (algebraMap A B j₀) Qr Qm Qn ≫
      coefficientDrinfeldCompatibleLevelMap W hr hm hrm j₀ Pr Pm Qr Qm b =
    coefficientDrinfeldCompatibleLevelMap W hr hn (dvd_trans hrm hmn) j₀ Pr Pn Qr Qn b ≫
      (projectiveCommGroupScheme W).drinfeldCompatibleLevelTransition
        (R := A) hr hm hn hrm hmn b j₀ Pr Pm Pn := by
  letI : Algebra A Qr.B₀ := ((algebraMap B Qr.B₀).comp (algebraMap A B)).toAlgebra
  letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
  letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
  apply pullback.hom_ext
  · change _ ≫ (projectiveCommGroupScheme W).drinfeldCompatibleLevelUpper
        (R := A) hr hm hrm b j₀ Pr Pm =
      _ ≫ (projectiveCommGroupScheme W).drinfeldCompatibleLevelUpper
        (R := A) hr hm hrm b j₀ Pr Pm
    simp only [Category.assoc, coefficientDrinfeldCompatibleLevelMap_upper,
      coefficientDrinfeldCompatibleLevelMap_upper_assoc,
      CommGroupSchemeOver.drinfeldCompatibleLevelTransition_upper,
      CommGroupSchemeOver.drinfeldCompatibleLevelTransition_upper_assoc]
    exact congrArg
      (fun f : Spec (CommRingCat.of Qn.B₀) ⟶ Spec (CommRingCat.of Pm.B₀) =>
        (projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldCompatibleLevelUpper
          (R := B) hr hn (dvd_trans hrm hmn)
          (coefficientDrinfeldBaseMarking W (algebraMap A B) r b)
          (algebraMap A B j₀) Qr Qn ≫ f)
      (drinfeldLevelForgetScheme_coefficient W hm hn hmn j₀ Pm Pn Qm Qn)
  · change _ ≫ (projectiveCommGroupScheme W).drinfeldCompatibleLevelStruct
        (R := A) hr hm hrm b j₀ Pr Pm =
      _ ≫ (projectiveCommGroupScheme W).drinfeldCompatibleLevelStruct
        (R := A) hr hm hrm b j₀ Pr Pm
    simp only [Category.assoc, coefficientDrinfeldCompatibleLevelMap_over,
      coefficientDrinfeldCompatibleLevelMap_over_assoc,
      CommGroupSchemeOver.drinfeldCompatibleLevelTransition_over,
      CommGroupSchemeOver.drinfeldCompatibleLevelTransition_over_assoc]

end VasiuICM.WeierstrassCubic
