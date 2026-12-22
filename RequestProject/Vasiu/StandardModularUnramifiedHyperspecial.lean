import RequestProject.Vasiu.StandardModularPGL2Hyperspecial
import RequestProject.Vasiu.StandardModularClosureGeometricReductivity
import RequestProject.Vasiu.StandardModularTargetGeometricReductivity

namespace VasiuICM
namespace StandardModularUnramifiedHyperspecial

open StandardModularClosureGeometricReductivity
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
/-- The exact standard cover has a smooth affine integral model, honest
connected reductive geometric fibres, and the specified rational generic
fibre.  Base change of this model to `Z_p` is therefore a reductive model of
the represented `Q_p` group. -/
def ExactCoverIsUnramifiedAtP (p : ℕ) (hp : p.Prime) : Prop :=
  (FixedStandardIntegralModelAtP.generalLinearTwo p hp).model.IsSmooth ∧
  StandardModularClosureGeometricReductivity.ExactClosureHasReductiveGeometricFibres
    p hp ∧
  (FixedStandardIntegralModelAtP.generalLinearTwo
    p hp).genericFibreComparison.IsIsomorphism

def ExactAdjointIsUnramifiedAtP (p : ℕ) (hp : p.Prime) : Prop :=
  (FixedStandardIntegralModelAtP.representedPGL2 p hp).model.IsSmooth ∧
  StandardModularPGL2GeometricReductivity.ExactPGL2HasReductiveGeometricFibres
    p hp ∧
  (FixedStandardIntegralModelAtP.representedPGL2
    p hp).genericFibreComparison.IsIsomorphism

def ExactTargetIsUnramifiedAtP (p : ℕ) (hp : p.Prime) : Prop :=
  (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
    p hp).model.IsSmooth ∧
  (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
    p hp).model.HasReductiveGeometricFibres ∧
  (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
    p hp).genericFibreComparison.IsIsomorphism

theorem exactCover_isUnramifiedAtP (p : ℕ) (hp : p.Prime) :
    ExactCoverIsUnramifiedAtP p hp := by
  exact ⟨StandardModularZariskiClosure.generalLinearTwo_isSmooth
    (IntLocalizedAt p hp),
    StandardModularClosureGeometricReductivity.exactClosure_hasReductiveGeometricFibres
      p hp,
    (FixedStandardIntegralModelAtP.generalLinearTwo
      p hp).genericFibreComparison_isIsomorphism⟩

theorem exactAdjoint_isUnramifiedAtP
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    ExactAdjointIsUnramifiedAtP p hp := by
  exact ⟨GL2AdjointIntegralModel.integralPGL2_isSmooth p hp five_le_p,
    StandardModularPGL2GeometricReductivity.integralPGL2_hasReductiveGeometricFibres
      p hp five_le_p,
    (FixedStandardIntegralModelAtP.representedPGL2
      p hp).genericFibreComparison_isIsomorphism⟩

theorem exactTarget_isUnramifiedAtP (p : ℕ) (hp : p.Prime) :
    ExactTargetIsUnramifiedAtP p hp := by
  exact ⟨standardToricTargetModel_isSmooth p hp,
    StandardModularTargetGeometricReductivity.exactTarget_hasIntrinsicReductiveGeometricFibres
      p hp,
    (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
      p hp).genericFibreComparison_isIsomorphism⟩

noncomputable def ExactCoverNamedLevelIsHyperspecial
    (p : ℕ) (hp : p.Prime) : Prop := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ExactCoverIsUnramifiedAtP p hp ∧
    (fixedCoverPAdicLevel p hp).subgroup =
      (FixedStandardIntegralModelAtP.generalLinearTwo p hp).padicIntegralLevel p

noncomputable def ExactAdjointNamedLevelIsHyperspecial
    (p : ℕ) (hp : p.Prime) : Prop := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ExactAdjointIsUnramifiedAtP p hp ∧
    (standardModularAdjointPAdicLevel p hp).subgroup =
      (FixedStandardIntegralModelAtP.representedPGL2 p hp).padicIntegralLevel p

noncomputable def ExactTargetNamedLevelIsHyperspecial
    (p : ℕ) (hp : p.Prime) : Prop := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ExactTargetIsUnramifiedAtP p hp ∧
    (fixedTargetPAdicLevel p hp).subgroup =
      (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative
        p hp).padicIntegralLevel p

theorem exactCover_namedLevel_isHyperspecial
    (p : ℕ) (hp : p.Prime) :
    ExactCoverNamedLevelIsHyperspecial p hp := by
  refine ⟨exactCover_isUnramifiedAtP p hp, ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  rfl

theorem exactAdjoint_namedLevel_isHyperspecial
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    ExactAdjointNamedLevelIsHyperspecial p hp := by
  refine ⟨exactAdjoint_isUnramifiedAtP p hp five_le_p, ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  exact StandardModularPGL2Hyperspecial.standardModularAdjointPAdicLevel_is_exact_integral_points
    p

theorem exactTarget_namedLevel_isHyperspecial
    (p : ℕ) (hp : p.Prime) :
    ExactTargetNamedLevelIsHyperspecial p hp := by
  refine ⟨exactTarget_isUnramifiedAtP p hp, ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  rfl

end StandardModularUnramifiedHyperspecial
end VasiuICM
