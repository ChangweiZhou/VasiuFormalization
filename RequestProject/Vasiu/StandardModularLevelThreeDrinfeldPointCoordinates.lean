import RequestProject.Vasiu.StandardModularLevelThreeDrinfeldPointBase
import RequestProject.Vasiu.WeierstrassCubicIntrinsicThreeMarking

/-! # Extract affine coordinates from an actual intrinsic three-point

The sections over the identity are the same underlying scheme maps as the
original test-algebra point. Coordinate extraction uses the accepted intrinsic
basis theorem, with the change of section proof handled abstractly.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory NeronModelInfra WeierstrassCubic
open VasiuFLT.ModularCurve

theorem exists_affineCoordinates_of_drinfeldThreePoint
    {T : Type} [CommRing T] (W : WeierstrassCurve T) [W.IsElliptic]
    (h3 : IsUnit (3 : T))
    (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := T) 3 T) :
    ∃ f g : AffineCoordinateRing W →ₐ[T] T,
      ∃ hL : IsLevelPStructure W 3 (affineCoordinateMarking W f g),
        (affineGroupSection W f).1 = b.1.1.1 ∧
        (affineGroupSection W g).1 = b.1.2.1 := by
  obtain ⟨f, g, hf, hg, hL⟩ := exists_affineCoordinates_of_intrinsicThreeBasis W h3
    (drinfeldPointBaseSection (projectiveCommGroupScheme W) b.1.1)
    (drinfeldPointBaseSection (projectiveCommGroupScheme W) b.1.2)
    (drinfeldPointBaseBasis (projectiveCommGroupScheme W) 3 b)
  exact ⟨f, g, hL,
    drinfeldPointBaseSection_eq_val (projectiveCommGroupScheme W) (affineGroupSection W f) b.1.1 hf,
    drinfeldPointBaseSection_eq_val (projectiveCommGroupScheme W) (affineGroupSection W g) b.1.2 hg⟩

end VasiuICM.StandardModularIntegralLevelThree
