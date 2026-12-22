import RequestProject.Vasiu.AdjointExplicitUnitChartPointLift
import RequestProject.Vasiu.IdempotentQuotientChartGluing

/-! Glue the actual U/V chart lifts along complementary idempotent factors.
Only the selected combination must be a unit; neither chart value is assumed
to be a global unit. -/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.GL2Adjoint
open AffineGroupHopf IdempotentQuotientChartGluing
variable {R : Type} [CommRing R] [Algebra ℚ R]

def idempotentChartPointLift (φ : pgl2.Coord →ₐ[ℚ] R)
    (e : R) (he : IsIdempotentElem e)
    (hW : IsUnit (e * φ chartU + (1 - e) * φ chartV)) : gl2.Coord →ₐ[ℚ] R :=
  glue e he
    (unitPointLiftU ((Ideal.Quotient.mkₐ ℚ (Ideal.span {1 - e})).comp φ)
      (left_chart_isUnit e (φ chartU) (φ chartV) hW))
    (unitPointLiftV ((Ideal.Quotient.mkₐ ℚ (Ideal.span {e})).comp φ)
      (right_chart_isUnit e (φ chartU) (φ chartV) hW))

theorem idempotentChartPointLift_over (φ : pgl2.Coord →ₐ[ℚ] R)
    (e : R) (he : IsIdempotentElem e)
    (hW : IsUnit (e * φ chartU + (1 - e) * φ chartV)) (a : pgl2.Coord) :
    idempotentChartPointLift φ e he hW (adjointQuotient a) = φ a := by
  apply (decomposition (k := ℚ) e he).injective
  apply Prod.ext
  · change Ideal.Quotient.mk (Ideal.span {1 - e})
      (idempotentChartPointLift φ e he hW (adjointQuotient a)) =
      Ideal.Quotient.mk (Ideal.span {1 - e}) (φ a)
    rw [idempotentChartPointLift, glue_left, unitPointLiftU_over]
    rfl
  · change Ideal.Quotient.mk (Ideal.span {e})
      (idempotentChartPointLift φ e he hW (adjointQuotient a)) =
      Ideal.Quotient.mk (Ideal.span {e}) (φ a)
    rw [idempotentChartPointLift, glue_right, unitPointLiftV_over]
    rfl

/-- An actual represented lift with its native point-map readback. -/
def idempotentChartLiftPoint (x : pgl2.Points R) (e : R)
    (he : IsIdempotentElem e)
    (hW : IsUnit (e * x chartU + (1 - e) * x chartV)) : gl2.Points R :=
  Points.ofAlgHom (idempotentChartPointLift (Points.toAlgHom x) e he hW)

theorem idempotentChartLiftPoint_over (x : pgl2.Points R) (e : R)
    (he : IsIdempotentElem e)
    (hW : IsUnit (e * x chartU + (1 - e) * x chartV)) :
    Hom.pointsMap adjointQuotient (idempotentChartLiftPoint x e he hW) = x := by
  apply Points.ext
  intro a
  exact idempotentChartPointLift_over (Points.toAlgHom x) e he hW a

#print axioms idempotentChartPointLift
#print axioms idempotentChartPointLift_over
#print axioms idempotentChartLiftPoint_over
end VasiuICM.GL2Adjoint
