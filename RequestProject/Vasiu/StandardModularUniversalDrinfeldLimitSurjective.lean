import RequestProject.Vasiu.StandardModularUniversalDrinfeldTransitionSurjective
import RequestProject.Concrete.LevelModuliLimitSurjectivity

/-!
# Surjectivity and nonemptiness of the original genuine Drinfeld limit

These statements concern `universalDrinfeldLimit`, the already constructed
`Spec` of the colimit of the chosen original representing rings. They use the
proved section-scaling transition maps and the proved geometric nonemptiness
of the original finite levels.
-/

noncomputable section

namespace VasiuICM.StandardModularUniversalProjectiveCurve

open AlgebraicGeometry CategoryTheory Limits
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

/-- The actual inverse limit surjects onto every original finite level. -/
theorem universalDrinfeldLimit_proj_surjective (i : UnitDrinfeldLevel R) :
    Function.Surjective ((universalDrinfeldTower R).proj i) :=
  (universalDrinfeldTower R).proj_surjective
    (fun h => universalDrinfeldTower_transition_surjective R h) i

instance universalDrinfeldLimit_proj_surjective_inst (i : UnitDrinfeldLevel R) :
    Surjective ((universalDrinfeldTower R).proj i) :=
  ⟨universalDrinfeldLimit_proj_surjective R i⟩

/-- Whenever there is an invertible level, the original inverse limit
surjects onto the original arithmetic parameter scheme. -/
theorem universalDrinfeldLimit_struct_surjective [Nonempty (UnitDrinfeldLevel R)] :
    Function.Surjective ((universalDrinfeldTower R).limitStruct) :=
  (universalDrinfeldTower R).limitStruct_surjective
    (fun h => universalDrinfeldTower_transition_surjective R h)
    (universalDrinfeldTower_struct_surjective R)

instance universalDrinfeldLimit_struct_surjective_inst [Nonempty (UnitDrinfeldLevel R)] :
    Surjective ((universalDrinfeldTower R).limitStruct) :=
  ⟨universalDrinfeldLimit_struct_surjective R⟩

/-- Nonemptiness is deduced from the original coefficient ring and the
geometric finite-level theorem. The empty-index case is handled by the
existing categorical limit construction as well. -/
instance universalDrinfeldLimit_nonempty [Nontrivial (CoordinateRing R)] :
    Nonempty (universalDrinfeldLimit R) :=
  (universalDrinfeldTower R).limitModel_nonempty

/-- The existing colimit of the original chosen rings is a nonzero ring. -/
instance universalDrinfeldLimitRing_nontrivial [Nontrivial (CoordinateRing R)] :
    Nontrivial (universalDrinfeldTower R).limitRing := by
  obtain ⟨x⟩ := universalDrinfeldLimit_nonempty R
  exact PrimeSpectrum.nontrivial x

end VasiuICM.StandardModularUniversalProjectiveCurve
