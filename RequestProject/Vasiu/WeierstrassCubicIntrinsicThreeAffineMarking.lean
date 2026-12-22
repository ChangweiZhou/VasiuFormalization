import RequestProject.Vasiu.WeierstrassCubicIntrinsicThreeBasisDisjoint
import RequestProject.Vasiu.WeierstrassCubicAffineIndependenceUnit
import RequestProject.Vasiu.WeierstrassCubicProjectiveRelativeDimension
import RequestProject.Vasiu.WeierstrassCubicAffineThreeDivision
import RequestProject.External.FLT.LevelThreeNormalForm.CoordinateTransport

/-! # The coordinate level predicate follows from the original intrinsic basis

For actual affine sections of any elliptic Weierstrass equation with 3
invertible, all six coordinate-level conditions are consequences of the
original graph-product Drinfeld basis. No reducedness, independent coordinate
condition, tangent denominator, or division-polynomial equation is assumed.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits VasiuFLT.ModularCurve

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]
local notation "G" => projectiveCommGroupScheme W
local notation "S" => Spec (CommRingCat.of A)

/-- The original four coordinates of two actual affine sections. -/
def affineCoordinateMarking (f g : AffineCoordinateRing W →ₐ[A] A) : LevelPData A :=
  ⟨f (affineX W), f (affineY W), g (affineX W), g (affineY W)⟩

/-- All six coordinate conditions are proved from the actual intrinsic basis. -/
theorem isLevelPStructure_of_affineIntrinsicThreeBasis
    (h3 : IsUnit (3 : A)) (f g : AffineCoordinateRing W →ₐ[A] A)
    (h : (G).IsDrinfeldBasisOver 3 (𝟙 S)
      (affineGroupSection W f) (affineGroupSection W g)) :
    IsLevelPStructure W 3 (affineCoordinateMarking W f g) := by
  letI : IsSeparated (G).hom := by
    change IsSeparated (structureMorphism W)
    dsimp only [structureMorphism]
    infer_instance
  letI : SmoothOfRelativeDimension 1 (G).hom :=
    projectiveScheme_structure_smoothOfRelativeDimension W
  letI : Etale ((G).torsion 3).hom := projectiveCommGroupScheme_torsion_etale W 3 h3
  obtain ⟨hpInv, hqInv⟩ := intrinsicThreeBasis_disjoint_inverses W
    (affineGroupSection W f) (affineGroupSection W g) h
  obtain ⟨hpq, hpnq⟩ := intrinsicThreeBasis_cross_disjoint W
    (affineGroupSection W f) (affineGroupSection W g) h
  have hpUnit := isUnit_tangent_denominator_of_disjoint_inverse W f hpInv
  have hqUnit := isUnit_tangent_denominator_of_disjoint_inverse W g hqInv
  have hxUnit := isUnit_X_sub_of_disjoint_and_disjoint_inverse W f g hpq hpnq
  obtain ⟨hpDouble, hqDouble⟩ := affineIntrinsicThreeBasis_double_eq_inverse W f g h
  refine ⟨affineCoordinateAlgHom_equation W f, affineCoordinateAlgHom_equation W g,
    prePsi_three_eq_zero_of_double_eq_inverse W f hpUnit hpDouble,
    prePsi_three_eq_zero_of_double_eq_inverse W g hqUnit hqDouble, ?_, ?_⟩
  · simpa only [affineCoordinateMarking, indepElt_three] using! hxUnit
  · simpa only [affineCoordinateMarking, indepElt_three, neg_sub] using! hxUnit.neg

end VasiuICM.WeierstrassCubic

#check VasiuICM.WeierstrassCubic.isLevelPStructure_of_affineIntrinsicThreeBasis
