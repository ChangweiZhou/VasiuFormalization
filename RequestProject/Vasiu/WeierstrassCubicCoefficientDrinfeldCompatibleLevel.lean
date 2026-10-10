import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldForgettingCartesian
import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldMarkingScheme
import RequestProject.Vasiu.WeierstrassCubicCoefficientFibrePullback

/-! # Actual coefficient base change of the prescribed-marking fibre

The lower marking is the pulled-back original basis. The actual forgetting
and marking squares construct the map of the existing representing fibres;
cartesianness is proved from the constructed finite-level comparisons.
-/
set_option autoImplicit false
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (W : WeierstrassCurve A) [W.IsElliptic]

local instance coefficientCompatibleLevel_separated {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

local instance coefficientCompatibleLevel_dimension {R : Type u} [CommRing R]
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

variable (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := A) m A)

/-- The original compatible-marking fibres have their canonical coefficient map. -/
def coefficientDrinfeldCompatibleLevelMap :
    letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
    letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
    (projectiveCommGroupScheme (W.map (algebraMap A B))).DrinfeldCompatibleLevel
      (R := B) hm hn hmn (coefficientDrinfeldBaseMarking W (algebraMap A B) m b)
      (algebraMap A B j₀) Qm Qn ⟶
    (projectiveCommGroupScheme W).DrinfeldCompatibleLevel (R := A) hm hn hmn b j₀ Pm Pn := by
  letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
  letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
  exact pullback.map _ _ _ _
    (Spec.map (CommRingCat.ofHom (coefficientDrinfeldLevelHom W n j₀ Pn Qn).toRingHom))
    (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (Spec.map (CommRingCat.ofHom (coefficientDrinfeldLevelHom W m j₀ Pm Qm).toRingHom))
    (drinfeldLevelForgetScheme_coefficient W hm hn hmn j₀ Pm Pn Qm Qn)
    (drinfeldBasisSection_coefficient W m j₀ Pm Qm b)

@[reassoc] theorem coefficientDrinfeldCompatibleLevelMap_upper :
    letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
    letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
    coefficientDrinfeldCompatibleLevelMap W hm hn hmn j₀ Pm Pn Qm Qn b ≫
      (projectiveCommGroupScheme W).drinfeldCompatibleLevelUpper
        (R := A) hm hn hmn b j₀ Pm Pn =
    (projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldCompatibleLevelUpper
      (R := B) hm hn hmn (coefficientDrinfeldBaseMarking W (algebraMap A B) m b)
      (algebraMap A B j₀) Qm Qn ≫
    Spec.map (CommRingCat.ofHom (coefficientDrinfeldLevelHom W n j₀ Pn Qn).toRingHom) := by
  letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
  letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
  simp only [coefficientDrinfeldCompatibleLevelMap,
    CommGroupSchemeOver.drinfeldCompatibleLevelUpper, pullback.map, pullback.lift_fst]

@[reassoc] theorem coefficientDrinfeldCompatibleLevelMap_over :
    letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
    letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
    coefficientDrinfeldCompatibleLevelMap W hm hn hmn j₀ Pm Pn Qm Qn b ≫
      (projectiveCommGroupScheme W).drinfeldCompatibleLevelStruct
        (R := A) hm hn hmn b j₀ Pm Pn =
    (projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldCompatibleLevelStruct
      (R := B) hm hn hmn (coefficientDrinfeldBaseMarking W (algebraMap A B) m b)
      (algebraMap A B j₀) Qm Qn ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
  letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
  letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
  simp only [coefficientDrinfeldCompatibleLevelMap,
    CommGroupSchemeOver.drinfeldCompatibleLevelStruct, pullback.map, pullback.lift_snd]

theorem coefficientDrinfeldCompatibleLevel_isPullback :
    letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
    letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
    IsPullback (coefficientDrinfeldCompatibleLevelMap W hm hn hmn j₀ Pm Pn Qm Qn b)
      ((projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldCompatibleLevelStruct
        (R := B) hm hn hmn (coefficientDrinfeldBaseMarking W (algebraMap A B) m b)
        (algebraMap A B j₀) Qm Qn)
      ((projectiveCommGroupScheme W).drinfeldCompatibleLevelStruct
        (R := A) hm hn hmn b j₀ Pm Pn)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
  letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
  exact coefficientFibre_isPullback _ _ _ _ _ _ _
    (drinfeldLevelForgetScheme_coefficient W hm hn hmn j₀ Pm Pn Qm Qn)
    (drinfeldBasisSection_coefficient W m j₀ Pm Qm b)
    (coefficientDrinfeldForgetting_isPullback W hm hn hmn j₀ Pm Pn Qm Qn)

/-- The actual prescribed-marking fibre is the base change of the original one. -/
def coefficientDrinfeldCompatibleLevelBaseChangeIso :
    (projectiveCommGroupScheme (W.map (algebraMap A B))).DrinfeldCompatibleLevel
      (R := B) hm hn hmn (coefficientDrinfeldBaseMarking W (algebraMap A B) m b)
      (algebraMap A B j₀) Qm Qn ≅
    pullback ((projectiveCommGroupScheme W).drinfeldCompatibleLevelStruct
      (R := A) hm hn hmn b j₀ Pm Pn)
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  (coefficientDrinfeldCompatibleLevel_isPullback W hm hn hmn j₀ Pm Pn Qm Qn b).isoPullback

end VasiuICM.WeierstrassCubic
