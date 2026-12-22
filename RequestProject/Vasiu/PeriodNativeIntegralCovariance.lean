import RequestProject.Vasiu.PeriodNativeVariableChangeReadback
import RequestProject.Vasiu.StandardModularPeriodCovariance

/-! An actual native scheme isomorphism under any integral Hodge basis
change, simultaneously compatible with ALL original finite-level labels.
This extends the earlier residual-three classifier covariance geometrically. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass StandardModularFullLevelReduction
open StandardModularRationalHodgeStabilizer WeierstrassCubic
local instance periodNativeIntegralCovarianceElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 theorem exists_integralPeriodNativeIso (z : IntegralMatrixGL2) (J : HodgeDomain) :
    let K := rationalConjugateHodgePoint (integralMatrixPoint z) J
    ∃ e : projectiveScheme (model K) ≅ projectiveScheme (model J),
      e.hom ≫ structureMorphism (model J) = structureMorphism (model K) ∧
      yOriginSection (model K) ≫ e.hom = yOriginSection (model J) ∧
      ∀ (N : ℕ) (a b : ℤ),
        (affinePointToSection (model K) (periodLevelPoint K N a b)).val ≫ e.hom =
        (affinePointToSection (model J)
          (periodLevelPoint J N (z 1 1*a-z 0 1*b) (z 0 0*b-z 1 0*a))).val := by
  let K := rationalConjugateHodgePoint (integralMatrixPoint z) J
  let s : ℂ := (z 1 1:ℂ)-(z 1 0:ℂ)*period J
  have hperiod' : period K = ((z 0 0:ℂ)*period J-(z 0 1:ℂ))/s := by
    simpa [K,s,rationalToRealGL2_integralMatrixPoint z,integralMatrixToReals] using!
      period_rational_conjugation (integralMatrixPoint z) J
  have hs : s ≠ 0 := by
    intro h
    have hzero : period K=0 := by rw [hperiod',h]; simp
    exact period_im_ne_zero K (by simp [hzero])
  have hmem : ∀ w : ℂ, w ∈ (periodPair K).lattice ↔ s*w ∈ (periodPair J).lattice :=
    fun _ => scaled_periodLattice_mem_iff z J
  let C : WeierstrassCurve.VariableChange ℂ := ⟨Units.mk0 s hs,0,0,0⟩
  have hC : C • model K = model J := (curve_and_coordinates_of_homothety hs hmem).1
  let E := projectiveVariableChangeIsoOfCurveEq (model K) C (model J) hC
  refine ⟨E.symm,?_,?_,?_⟩
  · have h := projectiveVariableChangeIsoOfCurveEq_over (model K) C (model J) hC
    change E.inv ≫ structureMorphism (model J) = structureMorphism (model K)
    rw [← h,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  · have h := projectiveVariableChangeIsoOfCurveEq_origin (model K) C (model J) hC
    change yOriginSection (model K) ≫ E.inv = yOriginSection (model J)
    rw [← h,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · intro N a b
    apply periodNativeVariableChange_level_section K J C hC N a b
    change s*((a:ℂ)+(b:ℂ)*period K) = _
    rw [hperiod']
    push_cast
    field_simp [hs]
    dsimp only [s]
    ring

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_integralPeriodNativeIso
