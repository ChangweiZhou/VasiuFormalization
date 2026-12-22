import RequestProject.Vasiu.StandardModularResidualPeriodMarking
import RequestProject.Vasiu.StandardModularFieldClassifierSwap

/-!
# The actual residual period classifier and the marked swap

The residual matrix exchanges the two columns of the actual marking. The
normalization specification and the algebraic classifier swap law identify
its effect with the explicit coordinate-ring involution. This is the point
comparison needed for the subsequent adelic right-translation square.

It does not identify the legacy D-level without the actual change of marking,
and does not construct a level-indexed generic model boundary.
-/

noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization

open ModularCurveShimura StandardModularFineLevelThreeScheme WeierstrassCurve
open StandardModularDeckInvolution

/-- The matrix exchanging the two actual marked generators. -/
def residualSwapMatrix : ResidualLevelThreeBasis where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by decide
  inv_val := by decide

theorem residualPeriodPoint_swap_first (J : HodgeDomain) (g : ResidualLevelThreeBasis) :
    residualPeriodPoint J (g * residualSwapMatrix) (1, 0) =
      residualPeriodPoint J g (0, 1) := by
  rw [residualPeriodPoint_mul]
  congr 1 <;> simp [residualBasisChange_apply, residualSwapMatrix]

theorem residualPeriodPoint_swap_second (J : HodgeDomain) (g : ResidualLevelThreeBasis) :
    residualPeriodPoint J (g * residualSwapMatrix) (0, 1) =
      residualPeriodPoint J g (1, 0) := by
  rw [residualPeriodPoint_mul]
  congr 1 <;> simp [residualBasisChange_apply, residualSwapMatrix]

/-- Right multiplication by the actual swap matrix composes the actual
period classifying map with the explicit coordinate involution. -/
theorem residualPeriodClassifyingMap_swap (J : HodgeDomain) (g : ResidualLevelThreeBasis) :
    residualPeriodClassifyingMap J (g * residualSwapMatrix) =
      (residualPeriodClassifyingMap J g).comp sigmaAlg := by
  obtain ⟨V,x0,y0,x1,y1,hP,hQ,hp,hq,hV,h0x,h0y,h1x,h1y⟩ :=
    residualPeriodClassifyingMap_spec J g
  obtain ⟨V',x0',y0',x1',y1',hP',hQ',hp',hq',hV',h0x',h0y',h1x',h1y'⟩ :=
    residualPeriodClassifyingMap_spec J (g * residualSwapMatrix)
  have hpEq : Affine.Point.some _ _ hP' = Affine.Point.some _ _ hQ :=
    hp'.trans ((residualPeriodPoint_swap_first J g).trans hq.symm)
  have hqEq : Affine.Point.some _ _ hQ' = Affine.Point.some _ _ hP :=
    hq'.trans ((residualPeriodPoint_swap_second J g).trans hp.symm)
  have hx0 : x0' = x1 := by cases hpEq; rfl
  have hy0 : y0' = y1 := by cases hpEq; rfl
  have hx1 : x1' = x0 := by cases hqEq; rfl
  have hy1 : y1' = y0 := by cases hqEq; rfl
  apply classifyingMap_swap _ _ hV h0x h0y h1x h1y hV'
  · simpa [hx0] using! h0x'
  · simpa [hx0, hy0] using! h0y'
  · simpa [hx1] using! h1x'
  · simpa [hx1, hy1] using! h1y'

end VasiuICM.StandardModularPeriodUniformization

#print axioms VasiuICM.StandardModularPeriodUniformization.residualPeriodClassifyingMap_swap
