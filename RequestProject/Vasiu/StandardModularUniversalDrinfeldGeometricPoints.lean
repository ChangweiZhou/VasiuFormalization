import RequestProject.Vasiu.WeierstrassCubicGeometricDrinfeldBasis
import RequestProject.Vasiu.StandardModularUniversalDrinfeldEtaleTower
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Geometric points and surjectivity of the original Drinfeld tower

Every geometric coefficient point has a genuine intrinsic divisor basis at an
invertible level. Its classifying map lands in the tower's previously chosen
representing algebra. Applying this to algebraic closures of residue fields
proves that the original finite étale structure morphisms are surjective.

Nonemptiness is asserted only when the original coefficient ring is nontrivial.
No global basis or section of an arbitrary level over the coefficient ring is
asserted.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

/-- A genuine intrinsic basis exists above every geometric coefficient point. -/
theorem universalAbelianScheme_exists_geometricDrinfeldBasis
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R))
    {K : Type} [Field K] [IsAlgClosed K] (f : CoordinateRing R →+* K) :
    ∃ P Q : SchemeHomOver (Spec.map (CommRingCat.ofHom f))
      (universalAbelianScheme R).hom,
      (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver n
        (Spec.map (CommRingCat.ofHom f)) P Q := by
  classical
  haveI : IsSeparated (WeierstrassCubic.projectiveCommGroupScheme
      (universalCurve R)).hom :=
    inferInstanceAs (IsSeparated (universalAbelianScheme R).hom)
  haveI : IsFinite ((WeierstrassCubic.projectiveCommGroupScheme
      (universalCurve R)).torsion n).hom :=
    universalAbelianScheme_torsion_isFinite R n hn
  haveI : Etale ((WeierstrassCubic.projectiveCommGroupScheme
      (universalCurve R)).torsion n).hom :=
    universalAbelianScheme_torsion_etale R n hn
  have hnK : (n : K) ≠ 0 := by
    have hunit : IsUnit (n : K) := by simpa only [map_natCast] using! hn.map f
    exact hunit.ne_zero
  exact WeierstrassCubic.exists_geometricDrinfeldBasis (universalCurve R) f n hnK

/-- The represented intrinsic point functor is nonempty on every geometric
algebra over the original coefficient ring. -/
theorem universalDrinfeld_geometricPoints_nonempty
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R))
    (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K] :
    Nonempty ((universalDrinfeldLevelModuliDatum R n).Pt K) := by
  obtain ⟨P, Q, hPQ⟩ := universalAbelianScheme_exists_geometricDrinfeldBasis R n hn
    (algebraMap (CoordinateRing R) K)
  exact ⟨⟨(P, Q), hPQ⟩⟩

/-- An actual geometric point of the original intrinsic moduli datum. -/
def universalDrinfeldGeometricPoint (i : UnitDrinfeldLevel R)
    (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K] :
    (universalDrinfeldLevelModuliDatum R i.val).Pt K :=
  Classical.choice (universalDrinfeld_geometricPoints_nonempty R i.val i.isUnit K)

/-- Its classifying map uses the tower's original chosen representing algebra. -/
def universalDrinfeldGeometricEvaluation (i : UnitDrinfeldLevel R)
    (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K] :
    (universalDrinfeldPackage R i).B₀ →ₐ[CoordinateRing R] K :=
  (universalDrinfeldPackage R i).classify (universalDrinfeldGeometricPoint R i K)

theorem universalDrinfeldGeometricEvaluation_classifies (i : UnitDrinfeldLevel R)
    (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K] :
    (universalDrinfeldLevelModuliDatum R i.val).map
      (universalDrinfeldGeometricEvaluation R i K) (universalDrinfeldPackage R i).univ =
        universalDrinfeldGeometricPoint R i K :=
  (universalDrinfeldPackage R i).map_classify (universalDrinfeldGeometricPoint R i K)

/-- The corresponding geometric point of the original represented level. -/
def universalDrinfeldGeometricLift (i : UnitDrinfeldLevel R)
    (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K] :
    Spec (CommRingCat.of K) ⟶ (universalDrinfeldTower R).obj i :=
  Spec.map (CommRingCat.ofHom (universalDrinfeldGeometricEvaluation R i K).toRingHom)

@[reassoc] theorem universalDrinfeldGeometricLift_struct (i : UnitDrinfeldLevel R)
    (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K] :
    universalDrinfeldGeometricLift R i K ≫ (universalDrinfeldTower R).structMor i =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)) := by
  exact CommGroupSchemeOver.algebraSpecMap_over
    (universalDrinfeldGeometricEvaluation R i K)

/-- Every geometric morphism into the coefficient spectrum lifts to each
original represented invertible level. -/
theorem universalDrinfeldTower_exists_geometricLift (i : UnitDrinfeldLevel R)
    {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (CoordinateRing R))) :
    ∃ t : Spec (CommRingCat.of K) ⟶ (universalDrinfeldTower R).obj i,
      t ≫ (universalDrinfeldTower R).structMor i = s := by
  let f := (Spec.preimage s).hom
  letI : Algebra (CoordinateRing R) K := f.toAlgebra
  refine ⟨universalDrinfeldGeometricLift R i K, ?_⟩
  calc
    _ = Spec.map (CommRingCat.ofHom f) := universalDrinfeldGeometricLift_struct R i K
    _ = s := Spec.map_preimage s

/-- The original structure morphism is surjective, as witnessed by actual
geometric bases above algebraic closures of residue fields. -/
theorem universalDrinfeldTower_struct_surjective (i : UnitDrinfeldLevel R) :
    Function.Surjective ((universalDrinfeldTower R).structMor i) := by
  intro x
  let S := Spec (CommRingCat.of (CoordinateRing R))
  let K := AlgebraicClosure (S.residueField x)
  let s : Spec (CommRingCat.of K) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap (S.residueField x) K)) ≫
      S.fromSpecResidueField x
  obtain ⟨t, ht⟩ := universalDrinfeldTower_exists_geometricLift R i s
  let k : Spec (CommRingCat.of K) := default
  refine ⟨t k, ?_⟩
  change (t ≫ (universalDrinfeldTower R).structMor i) k = x
  rw [ht]
  exact S.fromSpecResidueField_apply x _

instance universalDrinfeldTower_struct_surjective_inst (i : UnitDrinfeldLevel R) :
    Surjective ((universalDrinfeldTower R).structMor i) :=
  ⟨universalDrinfeldTower_struct_surjective R i⟩

/-- The chosen levels form actual finite étale surjective covers of their base. -/
theorem universalDrinfeldTower_struct_finite_etale_surjective (i : UnitDrinfeldLevel R) :
    IsFinite ((universalDrinfeldTower R).structMor i) ∧
      Etale ((universalDrinfeldTower R).structMor i) ∧
      Surjective ((universalDrinfeldTower R).structMor i) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Faithful flatness holds for the original chosen representing algebra. -/
instance universalDrinfeldPackage_faithfullyFlat (i : UnitDrinfeldLevel R) :
    Module.FaithfullyFlat (CoordinateRing R) (universalDrinfeldPackage R i).B₀ := by
  apply RingHom.faithfullyFlat_algebraMap_iff.mp
  apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom
    (algebraMap (CoordinateRing R) (universalDrinfeldPackage R i).B₀))).mp
  exact ⟨universalDrinfeldTower_struct_flat R i,
    universalDrinfeldTower_struct_surjective_inst R i⟩

instance universalDrinfeldTower_obj_nonempty [Nontrivial (CoordinateRing R)]
    (i : UnitDrinfeldLevel R) : Nonempty ((universalDrinfeldTower R).obj i) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of (CoordinateRing R))))
  obtain ⟨y, _⟩ := universalDrinfeldTower_struct_surjective R i x
  exact ⟨y⟩

/-- Non-vacuity of the original chosen representing algebra follows whenever
the original coefficient ring is nontrivial. -/
instance universalDrinfeldPackage_nontrivial [Nontrivial (CoordinateRing R)]
    (i : UnitDrinfeldLevel R) : Nontrivial (universalDrinfeldPackage R i).B₀ := by
  obtain ⟨y⟩ := universalDrinfeldTower_obj_nonempty R i
  exact PrimeSpectrum.nontrivial y

end VasiuICM.StandardModularUniversalProjectiveCurve
