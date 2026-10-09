import RequestProject.Concrete.LevelModuliLimitPoints
import RequestProject.Vasiu.StandardModularUniversalDrinfeldTower

/-! # Compatible genuine markings on the original full-level limit

The actual colimit ring, with its original base maps, represents compatible
intrinsic divisor bases. Compatibility is precisely multiplication of both
sections by the quotient of the two levels.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory Limits StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]
variable (B : Type) [CommRing B] [Algebra (CoordinateRing R) B]

/-- Ring points of the original limit respecting its original coefficient base. -/
abbrev UniversalDrinfeldLimitPoint :=
  (universalDrinfeldTower R).LimitRingPoint B

/-- Compatible actual intrinsic divisor bases at all invertible levels. -/
abbrev UniversalDrinfeldCoherentBases :=
  (universalDrinfeldTower R).CoherentPoints B

/-- The original literal colimit represents the full compatible marking. -/
def universalDrinfeldLimitPointEquiv :
    UniversalDrinfeldLimitPoint R B ≃ UniversalDrinfeldCoherentBases R B :=
  (universalDrinfeldTower R).limitRingPointEquiv

variable {B}

/-- The first section of each actual basis scales to the first section below it. -/
theorem universalDrinfeldCoherentBases_first
    (x : UniversalDrinfeldCoherentBases R B) {i j : UnitDrinfeldLevel R} (h : i ≤ j) :
    (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ (j.val / i.val) (x.1 j).1.1 = (x.1 i).1.1 :=
  congrArg (fun y => y.1.1) (x.2 h)

/-- The second section scales by the same quotient, with no coprimality restriction. -/
theorem universalDrinfeldCoherentBases_second
    (x : UniversalDrinfeldCoherentBases R B) {i j : UnitDrinfeldLevel R} (h : i ≤ j) :
    (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ (j.val / i.val) (x.1 j).1.2 = (x.1 i).1.2 :=
  congrArg (fun y => y.1.2) (x.2 h)

/-- Every compatible family of actual basis pairs has a unique classifying
point of the original ring-colimit limit. -/
theorem existsUnique_universalDrinfeldLimitPoint
    (x : UniversalDrinfeldCoherentBases R B) :
    ∃! f : UniversalDrinfeldLimitPoint R B,
      universalDrinfeldLimitPointEquiv R B f = x := by
  exact ⟨(universalDrinfeldLimitPointEquiv R B).symm x,
    (universalDrinfeldLimitPointEquiv R B).apply_symm_apply x,
    fun f hf => (universalDrinfeldLimitPointEquiv R B).injective
      (hf.trans ((universalDrinfeldLimitPointEquiv R B).apply_symm_apply x).symm)⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
