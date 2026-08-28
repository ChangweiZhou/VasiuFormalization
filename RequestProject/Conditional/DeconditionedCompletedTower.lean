import RequestProject.Conditional.CompletedFirstBadStage

/-!
# Relative adjacent alternatives and the genuine first-bad-stage argument

This file records the deconditioned shape of the completed local `(2)`-group
argument corresponding to the adjacent steps in the streamlined reconstruction
of Vasiu's program.  In particular, an adjacent alternative is relative to the
preceding selected stage, rather than to the fixed bottom ring.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified

universe u v w

/-- **Relative selected adjacent alternative (`Vasiu_integral_models_streamlined.tex`, completed
local `(2)`-group argument).**  For an actual adjacent map `Sᵢ → Sᵢ₁`, either
that relative extension is étale or its generic fibre is genuinely quadratic
over `Sᵢ`.  This deliberately does not assert `Algebra.Etale R Sᵢ₁`. -/
def SelectedAdjacentAlternative
    (Sᵢ Sᵢ₁ : Type*) [CommRing Sᵢ] [IsDomain Sᵢ]
    [CommRing Sᵢ₁] [IsDomain Sᵢ₁]
    [Algebra Sᵢ Sᵢ₁] [FaithfulSMul Sᵢ Sᵢ₁] : Prop :=
  Algebra.Etale Sᵢ Sᵢ₁ ∨
    Nonempty (QuadraticGenericFiberData (R := Sᵢ) (E := Sᵢ₁))

/-- **Least bad index lemma (`Vasiu_integral_models_streamlined.tex`, first-bad-stage step).** For any finite sequence of propositions whose zeroth member holds and whose
last member fails, there is an adjacent pair `i,i+1` with the first good and the
second bad.  The witness is obtained from the least bad index, not from an
absolute adjacent dichotomy.
-/
theorem exists_firstBadStage {P : ℕ → Prop} (n : ℕ)
    (hzero : P 0) (hfinal : ¬ P n) :
    ∃ i < n, P i ∧ ¬ P (i + 1) := by
  -- By descending induction.
  induction' n with n ih;
  · contradiction;
  · grind +locals

/-- **Actual first-bad selected stage (`Vasiu_integral_models_streamlined.tex`, completed local
`(2)`-group argument).**  If the final selected completed stage is not étale,
there is a least transition whose source is étale over the fixed base and whose
target is not. -/
theorem CompletedSelectedStageTowerData.exists_firstBadStage
    {R V : Type*} [CommRing R] [CommRing V] [Algebra R V]
    (T : CompletedSelectedStageTowerData R V)
    (hfinal : ¬ T.selectedStageEtale T.length) :
    ∃ i < T.length,
      T.selectedStageEtale i ∧ ¬ T.selectedStageEtale (i + 1) := by
  exact VasiuICM.Conditional.exists_firstBadStage T.length
    T.selectedStageEtale_zero hfinal

/-- **Preceding-stage triviality (`Vasiu_integral_models_streamlined.tex`, first-bad-stage step).** At a first bad transition, strict henselianity, finiteness and locality identify
the preceding étale selected stage with the completed base.
-/
noncomputable def CompletedSelectedStageTowerData.precedingStageEquivBase
    {R : Type u} {V : Type v} [CommRing R] [IsLocalRing R]
    [CommRing V] [Algebra R V]
    (T : CompletedSelectedStageTowerData.{u, v, w} R V)
    (H : StrictHenselianEtaleLocalTrivialityPackage R)
    (i : ℕ) (hi : T.selectedStageEtale i) :
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    T.SelectedCompletedStage i ≃ₐ[R] R := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  letI := T.stageLocal i
  letI := T.stageFinite i
  letI : Algebra.Etale R (T.CompletedStage i) := hi
  exact Classical.choice (H.triviality (T.CompletedStage i))

/-- **Relative étale arm at a first bad stage (`Vasiu_integral_models_streamlined.tex`).**  Étaleness
of `Sᵢ₁` over `Sᵢ`, composed with étaleness of `Sᵢ` over `R`, contradicts the
badness of `Sᵢ₁`.
-/
theorem relativeEtaleArm_contradicts_firstBad
    {R Sᵢ Sᵢ₁ : Type*} [CommRing R] [CommRing Sᵢ] [CommRing Sᵢ₁]
    [Algebra R Sᵢ] [Algebra R Sᵢ₁] [Algebra Sᵢ Sᵢ₁]
    [IsScalarTower R Sᵢ Sᵢ₁]
    (hprev : Algebra.Etale R Sᵢ)
    (hadj : Algebra.Etale Sᵢ Sᵢ₁) : Algebra.Etale R Sᵢ₁ := by
  convert Algebra.Etale.comp R Sᵢ Sᵢ₁

end VasiuICM.Conditional