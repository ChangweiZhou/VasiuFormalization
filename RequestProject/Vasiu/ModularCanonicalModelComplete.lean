import RequestProject.Vasiu.CMMainTheorem
import RequestProject.Vasiu.CMStageReciprocity

/-!
# Unconditional Milestone M1: the modular tower is the canonical model and admits its ICM

With `CanonicalShimuraModel.cmMainTheorem` proved unconditionally in `CMMainTheorem.lean`,
`stage_isCanonicalModel` discharges the last hypothesis of `stage_isCanonicalModel_of_cmMainTheorem`
(`CMStageReciprocity.lean`). Together with `modular_targetMSpine_independentGeneric`
(`ModularTargetMIndependentGeneric.lean`), Milestone M1 (`GL₂`, `p ≥ 5`) is unconditionally
complete on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

namespace VasiuICM.StandardModularPeriodUniformization

open CanonicalShimuraModel

/-- **Unconditional canonical model theorem for the modular tower (`GL₂`, `p ≥ 5`).** -/
theorem stage_isCanonicalModel (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p) (hp5 : 5 ≤ p) :
    IsCanonicalModel (stageLevels p) (stageModel p) (stageModelUniformization p hp h3p) :=
  stage_isCanonicalModel_of_cmMainTheorem p hp h3p hp5 cmMainTheorem

end VasiuICM.StandardModularPeriodUniformization

#print axioms VasiuICM.CanonicalShimuraModel.cmMainTheorem
#print axioms VasiuICM.StandardModularPeriodUniformization.stage_isCanonicalModel
