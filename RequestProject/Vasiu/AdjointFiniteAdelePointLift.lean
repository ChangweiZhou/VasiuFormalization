import RequestProject.Vasiu.AdjointIdempotentChartPointLift
import RequestProject.Vasiu.FiniteAdeleUnitDifferenceSelector

/-! Genuine finite-adele points lift through the represented adjoint quotient.
The selector is an actual finite adele with a proved restricted-product inverse;
its complementary quotient charts are glued as rational-algebra maps. -/
noncomputable section
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.GL2Adjoint
open AffineGroupHopf FiniteAdeleUnitDifferenceSelector

theorem point_chart_difference (x : pgl2.Points RationalFiniteAdeleRing) :
    x chartU - x chartV = 1 := by
  have h := congrArg (Points.toAlgHom x) chartU_sub_chartV
  simpa only [map_sub, map_one] using! h

def finiteAdeleLiftPoint (x : pgl2.Points RationalFiniteAdeleRing) :
    gl2.Points RationalFiniteAdeleRing :=
  idempotentChartLiftPoint x (selectorIdempotent (x chartU))
    (selectorIdempotent_mul_self (x chartU)) (by
      rw [← selected_eq_patch]
      exact (selectedUnit (x chartU) (x chartV) (point_chart_difference x)).isUnit)

theorem finiteAdeleLiftPoint_over (x : pgl2.Points RationalFiniteAdeleRing) :
    Hom.pointsMap adjointQuotient (finiteAdeleLiftPoint x) = x :=
  idempotentChartLiftPoint_over x _ _ _

theorem adjointQuotient_finiteAdelePoints_surjective :
    Function.Surjective (Hom.pointsMap (A := RationalFiniteAdeleRing) adjointQuotient) :=
  fun x => ⟨finiteAdeleLiftPoint x, finiteAdeleLiftPoint_over x⟩

#print axioms point_chart_difference
#print axioms finiteAdeleLiftPoint_over
#print axioms adjointQuotient_finiteAdelePoints_surjective
end VasiuICM.GL2Adjoint
