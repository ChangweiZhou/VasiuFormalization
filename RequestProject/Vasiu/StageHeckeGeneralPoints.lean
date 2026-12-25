import RequestProject.Vasiu.StageHeckeDecomposition
import RequestProject.Vasiu.StageHeckeAwayPoints
import RequestProject.Vasiu.FullAdelicOriginalIntegralEquivariance
import RequestProject.Vasiu.FullAdelicOriginalScalarInvariance

set_option maxHeartbeats 1000000

/-!
# General Hecke maps between finite levels

For every adelic matrix `G` with `G⁻¹ K(N) G ⊆ K(N')` there is a morphism of finite-level schemes
`Sh_N → Sh_N'` that is right translation by `G` on complex points.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFullLevelReduction

variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p) (hp5 : 5 ≤ p)

include hp5 in
theorem exists_stageHecke (N N' : AwayRationalDrinfeldIndex p) (G : FiniteAdeleMatrixGL2)
    (hG : ∀ k ∈ generalLinearTwoMatrixPrincipalLevel N.val,
      G⁻¹ * k * G ∈ generalLinearTwoMatrixPrincipalLevel N'.val) :
    ∃ T : Spec ((awayIndependentRationalRingDiagram p).obj N) ⟶
        Spec ((awayIndependentRationalRingDiagram p).obj N'),
      ∀ (J : HodgeDomain) (x : FiniteAdeleMatrixGL2),
        fullAdelicOriginalStagePoint p hp h3p N J x ≫ T =
          fullAdelicOriginalStagePoint p hp h3p N' J (x * G) := by
  obtain ⟨r, hinv, F, hF, hGd, hH⟩ := exists_hecke_decomposition p hp N N' G hG
  obtain ⟨T, hT⟩ := exists_stageHeckeAway p hp hp5 h3p N N' hinv⁻¹ hH
  refine ⟨T, fun J x => ?_⟩
  rw [stageHeckeAway_points p hp h3p hp5 N N' hinv⁻¹ T hT J x, inv_inv, hGd]
  unfold fullAdelicOriginalStagePoint
  rw [← mul_assoc, ← mul_assoc, fullAdelicOriginalLimitPoint_rationalScalar,
    fullAdelicOriginalLimitPoint_restrictionKernel p hp h3p J _ F hF]

end VasiuICM.StandardModularPeriodUniformization
