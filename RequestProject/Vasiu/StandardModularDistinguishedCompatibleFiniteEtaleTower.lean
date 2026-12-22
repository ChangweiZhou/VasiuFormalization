import RequestProject.Vasiu.StandardModularDistinguishedCompatibleEtale
import RequestProject.Vasiu.StandardModularDistinguishedCompatibleAffine
import RequestProject.Vasiu.StandardModularDistinguishedCompatibleTransitionGeometry

/-! # The actual finite etale tower of prescribed-marking fibres -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits

namespace VasiuICM.StandardModularDistinguishedCompatible
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

variable (R : Type) [CommRing R]

instance level_nonempty : Nonempty (Level R) := ⟨baseLevel R⟩

/-- The existing common invertible refinement still refines level three. -/
instance level_directed : IsDirected (Level R) (· ≤ ·) where
  directed i j := by
    let k : UnitDrinfeldLevel R :=
      ⟨i.1.val * j.1.val, le_trans i.1.two_le
          (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 2) j.1.two_le)),
        by simpa only [Nat.cast_mul] using! i.1.isUnit.mul j.1.isUnit⟩
    exact ⟨⟨k, dvd_trans i.2 (dvd_mul_right _ _)⟩,
      dvd_mul_right _ _, dvd_mul_left _ _⟩

/-- Every geometric and categorical field is supplied by the actual fibre theorems. -/
def finiteEtaleTower : ProEtale.FiniteEtaleTower
    (Spec (CommRingCat.of (CoordinateRing R))) where
  Level := Level R
  levelPreorder := inferInstance
  levelNonempty := level_nonempty R
  levelDirected := level_directed R
  obj := fibre R
  toBase := struct R
  toBase_etale := struct_etale R
  toBase_surjective := struct_surjective R
  transition := transition R
  transition_surjective := transition_surjective R
  transition_over := transition_over R
  transition_id := transition_self R
  transition_comp := transition_comp R

/-- The packaged tower has precisely the existing actual scheme diagram. -/
theorem finiteEtaleTower_diagram : (finiteEtaleTower R).diagram = diagram R := rfl

instance finiteEtaleTower_affine (i : Level R) :
    IsAffine ((finiteEtaleTower R).obj i) := fibre_affine R i

end VasiuICM.StandardModularDistinguishedCompatible

#check VasiuICM.StandardModularDistinguishedCompatible.finiteEtaleTower
