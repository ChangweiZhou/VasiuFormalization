import RequestProject.Conditional.NilpotentLayerQuotient
import RequestProject.Conditional.ProjectorKernelCentrality

/-!
# One-step and finite nilpotent torus-Lie alignment

This file gives the corrected AE.3 induction relative to exact smooth-group and
maximal-torus lifting interfaces.  The algebraic linearization and projector
kernel replacement are verified locally.  Smooth realization supplies an
actual group-valued infinitesimal point, while the source transition theorem
identifies its conjugation with improvement to the next congruence layer.
-/

namespace VasiuICM

universe uR uM uH uAuxStep
-- uAuxStep: universe that Lean 4.28 added to the structure below automatically (Lean 4.31 needs it named).
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

namespace AE3ProjectorCorrectionData

/-- **Smooth infinitesimal realization input in corrected AE.3.**  It is
indexed by the actual smooth group, square-zero layer, and projected Lie
element.  Its conclusion is only an actual near-identity group point with the
specified first-order matrix. -/
structure SmoothLieCorrectionInterface
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (A : Module.End R M) (SmoothGroup : Type uH) where
  isGroupPoint : SmoothGroup → Prop
  identityPoint : SmoothGroup
  matrix : SmoothGroup → Module.End R M
  layer : Submodule R (Module.End R M)
  nextLayer : Submodule R (Module.End R M)
  projected_mem_lie : D.projector A ∈ D.Lie
  exists_correction : ∃ h,
    isGroupPoint h ∧ matrix h - LinearMap.id ∈ layer ∧
      matrix h - LinearMap.id - D.projector A ∈ nextLayer

/-- **One actual stage of the corrected AE.3 torus-Lie induction.**  The
transition theorem is the exact maximal-torus lifting input: after the verified
unit linearization, verified projector-kernel replacement, and smooth
realization, the actual congruence improves by one layer. -/
structure TorusLieInductionStepData
    (D : AE3ProjectorCorrectionData (R := R) (M := M)) where
  j : ℕ
  positive_j : 1 ≤ j
  A : Module.End R M
  x : Module.End R M
  currentAgreement : Prop
  nextAgreement : Prop
  A_square_zero : A * A = 0
  mixed_quadratic_zero : A * x * A = 0
  projectorSource : ProjectorKernelCentralitySource D
  source_A : projectorSource.A = A
  source_x : projectorSource.x = x
  x_mem_torus : x ∈ D.TorusLie₁
  SmoothGroup : Type uH
  smooth : SmoothLieCorrectionInterface D A SmoothGroup
  improve_of_correction :
    currentAgreement →
    (oneAddUnit A A_square_zero : Module.End R M) * x *
      ((↑((oneAddUnit A A_square_zero)⁻¹) : Module.End R M)) =
        x + (A * x - x * A) →
    (A - D.projector A) * x - x * (A - D.projector A) ∈
      projectorSource.nextLayer →
    (∃ h, smooth.isGroupPoint h ∧ smooth.matrix h - LinearMap.id ∈ smooth.layer ∧
      smooth.matrix h - LinearMap.id - D.projector A ∈ smooth.nextLayer) →
    nextAgreement

/-- **One corrected AE.3 induction step.**  Equality modulo `N^j`, genuine
unit-conjugation linearization, derived projector-kernel centrality, and smooth
realization together improve equality to the next layer. -/
theorem torusLie_equal_mod_succ
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (S : TorusLieInductionStepData D)
    (current : S.currentAgreement) : S.nextAgreement := by
  apply S.improve_of_correction current
  · exact nilpotent_conjugation_linearization_unit S.A S.x
      S.A_square_zero S.mixed_quadratic_zero
  · have h := D.projectorKernel_commutator_mem_nextLayer S.projectorSource
    simpa [S.source_A, S.source_x] using! h
  · exact S.smooth.exists_correction

/-- **Exact finite nilpotent-induction package in corrected AE.3.**  `Agreement
j` is equality of the two actual lifted torus Lie algebras modulo `N^j`;
`stepData` instantiates the verified one-step theorem at every nonterminal
layer.  `nilpotence_closes` uses `N^e=0` to turn terminal congruence into actual
equality. -/
structure FiniteNilpotentTorusLieInductionData
    (D : AE3ProjectorCorrectionData (R := R) (M := M)) where
  exponent : ℕ
  positive_exponent : 1 ≤ exponent
  nilpotentIdeal : Ideal R
  nilpotent : nilpotentIdeal ^ exponent = ⊥
  Agreement : ℕ → Prop
  actualEquality : Prop
  agreement_one : Agreement 1
  stepData : ∀ j, 1 ≤ j → j < exponent → TorusLieInductionStepData.{uR, uM, uAuxStep} D
  step_current : ∀ j hj hje, (stepData j hj hje).currentAgreement = Agreement j
  step_next : ∀ j hj hje, (stepData j hj hje).nextAgreement = Agreement (j + 1)
  nilpotence_closes : Agreement exponent →
    nilpotentIdeal ^ exponent = ⊥ → actualEquality

/-- **Finite nilpotent torus-Lie alignment in corrected AE.3.**  Iterating the
verified local step through `N^j/N^(j+1)` and using `N^e=0` yields equality of
the two actual lifted torus Lie algebras over the full overlap. -/
theorem ae3_torusLie_equal_over_nilpotent_overlap
    (D : AE3ProjectorCorrectionData (R := R) (M := M))
    (I : FiniteNilpotentTorusLieInductionData D) : I.actualEquality := by
  have all : ∀ j, 1 ≤ j → j ≤ I.exponent → I.Agreement j := by
    intro j hj hje
    induction j, hj using Nat.le_induction with
    | base => exact I.agreement_one
    | succ j hj ih =>
        have hlt : j < I.exponent := by omega
        have hcurrent : (I.stepData j hj hlt).currentAgreement := by
          rw [I.step_current j hj hlt]
          exact ih (by omega)
        have hs := D.torusLie_equal_mod_succ (I.stepData j hj hlt) hcurrent
        rw [I.step_next j hj hlt] at hs
        exact hs
  exact I.nilpotence_closes (all I.exponent I.positive_exponent le_rfl)
    I.nilpotent

end AE3ProjectorCorrectionData
end VasiuICM

#print axioms VasiuICM.AE3ProjectorCorrectionData.torusLie_equal_mod_succ
#print axioms VasiuICM.AE3ProjectorCorrectionData.ae3_torusLie_equal_over_nilpotent_overlap
