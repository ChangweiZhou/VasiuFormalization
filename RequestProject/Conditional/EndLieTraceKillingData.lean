import RequestProject.Verified.ActualKillingForm
import RequestProject.Verified.EndomorphismTraceAdjointInvariance
import RequestProject.Conditional.DerivedOperatorMixedTensorActionCompatibility

/-!
# Target Lie algebra with perfect actual trace and Killing forms

This is the source-faithful input package for §3.2 and Proposition
`prop:lie-recovery` of `Vasiu_integral_models_streamlined.tex`.  It stores only
the target Lie subalgebra, finite freeness, and perfectness of the restrictions
of the canonical trace pairing and actual trace-of-adjoint Killing form.
Projectors and all three invariance equations are derived.
-/

universe uK uM

noncomputable section

-- Mathlib v4.31: the commutator Lie ring on an associative ring is no longer a global instance.
attribute [local instance 100] LieRing.ofAssociativeRing


variable (k : Type uK) (M : Type uM) [CommRing k] [AddCommGroup M] [Module k M]
  [Module.Free k M] [Module.Finite k M]

/-- **Perfect-form input in §3.2 and Proposition `prop:lie-recovery`.**  The
pairings are fixed to the canonical endomorphism trace and actual Killing
forms; no complement, operator, or invariance equation is stored. -/
structure EndLieTraceKillingData where
  g : LieSubalgebra k (Module.End k M)
  gFree : Module.Free k g
  gFinite : Module.Finite k g
  restrictedTraceEquiv : g ≃ₗ[k] Module.Dual k g
  restrictedTrace_compatibility : ∀ x : g,
    g.toSubmodule.subtype.dualMap
        (endomorphismTracePairingEquiv (R := k) (M := M) x) =
      restrictedTraceEquiv x
  killingEquiv : g ≃ₗ[k] Module.Dual k g
  killing_compatibility : killingEquiv.toLinearMap = actualKillingForm k g

namespace EndLieTraceKillingData

variable {k M} (D : EndLieTraceKillingData k M)

attribute [local instance] EndLieTraceKillingData.gFree
  EndLieTraceKillingData.gFinite

/-- **Forgetting only Lie structure in Proposition `prop:lie-recovery` gives
the existing actual-trace operator package.** -/
noncomputable def traceRestriction : EndTraceRestrictionData k M where
  g := D.g.toSubmodule
  restrictedTraceEquiv := D.restrictedTraceEquiv
  restriction_compatibility := D.restrictedTrace_compatibility

/-- **The existing three-operator package derived from the source-faithful
perfect actual forms in §3.2.** -/
noncomputable def toOperatorData : EndTraceKillingOperatorData k M where
  traceRestriction := D.traceRestriction
  killingEquiv := D.killingEquiv

/-- **Adjoint stability of the trace-orthogonal complement in §3.2.** -/
theorem traceOrthogonalComplement_ad_stable (X : D.g)
    {T : Module.End k M}
    (hT : T ∈ D.traceRestriction.orthogonalComplement) :
    endomorphismAdjointAction k M X T ∈
      D.traceRestriction.orthogonalComplement := by
  simp only [EndTraceRestrictionData.orthogonalComplement] at hT ⊢
  rw [PerfectRestrictionData.orthogonalComplement_eq_ker_restriction] at hT ⊢
  -- Goal: ambientRestriction([X,T]) = 0, i.e., ∀ Y ∈ g, Tr([X,T] Y) = 0
  rw [PerfectRestrictionData.ambientRestriction] at *
  rw [LinearMap.mem_ker] at *
  ext Y
  simp only [LinearMap.comp_apply] at *
  simp only [LinearMap.dualMap_apply] at *
  -- Unfold ambientPairing = endomorphismTracePairingEquiv and simplify
  simp only [EndTraceRestrictionData.toPerfectRestrictionData] at *
  -- hT: trace(T * Y) = 0 for all Y ∈ g
  -- Goal: trace(endAdjoint(X,T) * Y) = 0
  simp [endomorphismAdjointAction_apply]
  -- Goal: trace(XTY) - trace(TXY) = 0
  -- Using cyclic: trace(XTY) = trace(TYX)
  -- So = trace(T(YX-XY)) = trace(T[Y,X]) = -trace(T[X,Y]) = 0 since [X,Y] ∈ g and T ∈ g^⊥
  -- Goal: trace(XTY) - trace(TXY) = 0
  -- Using cyclic permutation: trace(XTY) = trace(YXT) = trace(TYX)
  -- So trace(XTY) - trace(TXY) = trace(TYX) - trace(TXY) = trace(T(YX-XY)) = trace(T[Y,X])
  -- Since [Y,X] ∈ g and T ∈ g^⊥, we have trace(T[Y,X]) = 0
  -- First establish: trace(XTY) = trace(TYX)
  set X' : Module.End k M := (X : Module.End k M)
  set Y' : Module.End k M := (Y : Module.End k M)
  have h1 : LinearMap.trace k M (X' * T * Y') = LinearMap.trace k M (T * Y' * X') := by
    calc LinearMap.trace k M (X' * T * Y')
        = LinearMap.trace k M (Y' * (X' * T)) := by rw [LinearMap.trace_mul_comm k (X' * T) Y']
      _ = LinearMap.trace k M ((Y' * X') * T) := by rw [← mul_assoc]
      _ = LinearMap.trace k M (T * (Y' * X')) := by rw [← LinearMap.trace_mul_comm k (Y' * X') T]
      _ = LinearMap.trace k M (T * Y' * X') := by rw [mul_assoc]
  -- Goal: trace((X' ∘ₗ T) ∘ₗ Y') - trace((T ∘ₗ X') ∘ₗ Y') = 0
  -- which is trace(X'TY') - trace(TX'Y') = 0
  show LinearMap.trace k M (X' * T * Y') - LinearMap.trace k M (T * X' * Y') = 0
  rw [h1]
  -- Goal: trace(T * Y' * X') - trace(T * X' * Y') = 0
  -- = trace(T * (Y' * X' - X' * Y')) = trace(T * [Y', X'])
  rw [← LinearMap.map_sub]
  rw [show T * Y' * X' - T * X' * Y' = T * (Y' * X' - X' * Y') by rw [mul_sub]; ac_rfl]
  -- Goal: trace(T * (Y' * X' - X' * Y')) = 0
  -- Note: Y' * X' - X' * Y' = [Y', X'] = -[X', Y']
  have hYg : (Y : Module.End k M) ∈ D.g := Y.2
  have bracket_in_g := D.g.lie_mem hYg X.2
  have bracket_eq : Y' * X' - X' * Y' = (⟨⁅(⟨Y, hYg⟩ : D.g), (X : D.g)⁆, bracket_in_g⟩ : D.g) := rfl
  rw [bracket_eq]
  -- Goal: trace(T * [Y, X]) = 0
  -- Since [Y, X] ∈ g and T ∈ g^⊥, this is 0
  have h2 := LinearMap.congr_fun hT ⟨⁅(⟨Y, hYg⟩ : D.g), (X : D.g)⁆, bracket_in_g⟩
  simp [endomorphismTracePairingEquiv_apply] at h2
  exact h2

/-- **Equivariance of the trace-orthogonal decomposition in §3.2.**  Both the
target Lie algebra and its trace orthogonal are stable under target adjoint
action. -/
theorem orthogonal_decomposition_ad_equivariant (X : D.g)
    (T : Module.End k M) :
    (D.traceRestriction.summandProjection
        (endomorphismAdjointAction k M X T) : Module.End k M) =
      endomorphismAdjointAction k M X
        (D.traceRestriction.summandProjection T : Module.End k M) := by
  -- First establish a local copy of the orthogonality stability result
  have orthogonal_stable : ∀ {T : Module.End k M},
      T ∈ D.traceRestriction.orthogonalComplement →
      endomorphismAdjointAction k M X T ∈ D.traceRestriction.orthogonalComplement := by
    intro T hT
    simp only [EndTraceRestrictionData.orthogonalComplement] at hT ⊢
    rw [PerfectRestrictionData.orthogonalComplement_eq_ker_restriction] at hT ⊢
    -- Goal: ambientRestriction([X,T]) = 0, i.e., ∀ Y ∈ g, Tr([X,T] Y) = 0
    rw [PerfectRestrictionData.ambientRestriction] at *
    rw [LinearMap.mem_ker] at *
    ext Y
    simp only [LinearMap.comp_apply] at *
    simp only [LinearMap.dualMap_apply] at *
    -- Unfold ambientPairing = endomorphismTracePairingEquiv and simplify
    simp only [EndTraceRestrictionData.toPerfectRestrictionData] at *
    -- hT: trace(T * Y) = 0 for all Y ∈ g
    -- Goal: trace(endAdjoint(X,T) * Y) = 0
    simp [endomorphismAdjointAction_apply]
    -- Goal: trace(XTY) - trace(TXY) = 0
    -- Using cyclic: trace(XTY) = trace(TYX)
    -- So = trace(T(YX-XY)) = trace(T[Y,X]) = -trace(T[X,Y]) = 0 since [X,Y] ∈ g and T ∈ g^⊥
    -- Goal: trace(XTY) - trace(TXY) = 0
    -- Using cyclic permutation: trace(XTY) = trace(YXT) = trace(TYX)
    -- So trace(XTY) - trace(TXY) = trace(TYX) - trace(TXY) = trace(T(YX-XY)) = trace(T[Y,X])
    -- Since [Y,X] ∈ g and T ∈ g^⊥, we have trace(T[Y,X]) = 0
    -- First establish: trace(XTY) = trace(TYX)
    set X' : Module.End k M := (X : Module.End k M)
    set Y' : Module.End k M := (Y : Module.End k M)
    have h1 : LinearMap.trace k M (X' * T * Y') = LinearMap.trace k M (T * Y' * X') := by
      calc LinearMap.trace k M (X' * T * Y')
          = LinearMap.trace k M (Y' * (X' * T)) := by rw [LinearMap.trace_mul_comm k (X' * T) Y']
        _ = LinearMap.trace k M ((Y' * X') * T) := by rw [← mul_assoc]
        _ = LinearMap.trace k M (T * (Y' * X')) := by rw [← LinearMap.trace_mul_comm k (Y' * X') T]
        _ = LinearMap.trace k M (T * Y' * X') := by rw [mul_assoc]
    -- Goal: trace((X' ∘ₗ T) ∘ₗ Y') - trace((T ∘ₗ X') ∘ₗ Y') = 0
    -- which is trace(X'TY') - trace(TX'Y') = 0
    show LinearMap.trace k M (X' * T * Y') - LinearMap.trace k M (T * X' * Y') = 0
    rw [h1]
    -- Goal: trace(T * Y' * X') - trace(T * X' * Y') = 0
    -- = trace(T * (Y' * X' - X' * Y')) = trace(T * [Y', X'])
    rw [← LinearMap.map_sub]
    rw [show T * Y' * X' - T * X' * Y' = T * (Y' * X' - X' * Y') by rw [mul_sub]; ac_rfl]
    -- Goal: trace(T * (Y' * X' - X' * Y')) = 0
    -- Note: Y' * X' - X' * Y' = [Y', X'] = -[X', Y']
    have hYg : (Y : Module.End k M) ∈ D.g := Y.2
    have bracket_in_g := D.g.lie_mem hYg X.2
    have bracket_eq : Y' * X' - X' * Y' = (⟨⁅(⟨Y, hYg⟩ : D.g), (X : D.g)⁆, bracket_in_g⟩ : D.g) := rfl
    rw [bracket_eq]
    -- Goal: trace(T * [Y, X]) = 0
    -- Since [Y, X] ∈ g and T ∈ g^⊥, this is 0
    have h2 := LinearMap.congr_fun hT ⟨⁅(⟨Y, hYg⟩ : D.g), (X : D.g)⁆, bracket_in_g⟩
    simp [endomorphismTracePairingEquiv_apply] at h2
    exact h2
  -- Now use orthogonal_stable to prove the main result
  -- Decompose T = π(T) + (T - π(T)) where π(T) ∈ g and T - π(T) ∈ g^⊥
  set π := D.traceRestriction.summandProjection with hπ
  have hπ_T : (π T : Module.End k M) ∈ D.g := Submodule.coe_mem _
  -- Key: T - π(T) ∈ g^⊥ because π is a projection onto g
  have hT_minus_πT : T - (π T : Module.End k M) ∈ D.traceRestriction.orthogonalComplement := by
    rw [EndTraceRestrictionData.orthogonalComplement]
    simp only [PerfectRestrictionData.orthogonalComplement, LinearMap.mem_ker]
    rw [LinearMap.map_sub]
    rw [hπ]
    have h : D.traceRestriction.toPerfectRestrictionData.summandProjection ↑(D.traceRestriction.summandProjection T) =
           D.traceRestriction.summandProjection T :=
      D.traceRestriction.toPerfectRestrictionData.summandProjection_apply_summand ⟨_, hπ_T⟩
    rw [h]
    show D.traceRestriction.toPerfectRestrictionData.summandProjection T -
         D.traceRestriction.toPerfectRestrictionData.summandProjection T = 0
    simp
  -- Adjoint action is linear
  have h_decomp : endomorphismAdjointAction k M X T =
      endomorphismAdjointAction k M X (π T : Module.End k M) +
      endomorphismAdjointAction k M X (T - (π T : Module.End k M)) := by
    have := LinearMap.map_sub (endomorphismAdjointAction k M X) T (π T)
    rw [this]
    abel
  -- [X, π(T)] ∈ g
  have h1 : endomorphismAdjointAction k M X (π T : Module.End k M) ∈ D.g := by
    simp [endomorphismAdjointAction_apply]
    exact D.g.lie_mem X.2 hπ_T
  -- [X, T - π(T)] ∈ g^⊥ by orthogonal_stable
  have h2 : endomorphismAdjointAction k M X (T - (π T : Module.End k M)) ∈ D.traceRestriction.orthogonalComplement :=
    orthogonal_stable hT_minus_πT
  -- π fixes elements of g
  have hπ_on_g : ∀ (z : D.g), π z = z := D.traceRestriction.toPerfectRestrictionData.summandProjection_apply_summand
  -- π sends elements of g^⊥ to 0
  have hπ_on_perp : ∀ z ∈ D.traceRestriction.orthogonalComplement, π z = 0 := by
    intro z hz
    rw [EndTraceRestrictionData.orthogonalComplement] at hz
    exact hz
  -- Now compute π([X, T])
  rw [h_decomp]
  rw [LinearMap.map_add]
  rw [hπ_on_g ⟨_, h1⟩]
  rw [hπ_on_perp _ h2]
  simp

/-- **The trace-derived projector commutes with target adjoint action in
§3.2.** -/
theorem projector_commutes_with_target_adjoint (X : D.g) :
    (endomorphismAdjointAction k M X).comp D.toOperatorData.projector =
      D.toOperatorData.projector.comp (endomorphismAdjointAction k M X) := by
  -- First prove the adjoint stability of the orthogonal complement
  have hstable : ∀ Y : D.g.toSubmodule, endomorphismAdjointAction k M (X : Module.End k M) Y ∈ D.g.toSubmodule := fun Y => by
    rw [endomorphismAdjointAction_apply]
    have : (X : Module.End k M).comp (Y : Module.End k M) - (Y : Module.End k M).comp (X : Module.End k M) = ⁅(X : Module.End k M), (Y : Module.End k M)⁆ := rfl
    rw [this]
    exact D.g.lie_mem X.2 Y.2
  -- Adjoint stability of the orthogonal complement
  have hadj_stable : ∀ P ∈ D.traceRestriction.orthogonalComplement,
      endomorphismAdjointAction k M (X : Module.End k M) P ∈ D.traceRestriction.orthogonalComplement := by
    intro P hP
    have eq1 : D.traceRestriction.orthogonalComplement = D.traceRestriction.toPerfectRestrictionData.orthogonalComplement := rfl
    rw [eq1] at hP ⊢
    rw [PerfectRestrictionData.mem_orthogonalComplement_iff] at hP ⊢
    apply trace_orthogonal_adjoint_closed k M (X : Module.End k M) P D.g.toSubmodule
    · intro Y
      rw [endomorphismAdjointAction_apply]
      have : (X : Module.End k M).comp (Y : Module.End k M) - (Y : Module.End k M).comp (X : Module.End k M) = ⁅(X : Module.End k M), (Y : Module.End k M)⁆ := rfl
      rw [this]
      exact D.g.lie_mem X.2 Y.2
    · exact hP
  -- Now prove the main equality using ext
  apply LinearMap.ext
  intro T
  simp only [LinearMap.comp_apply]
  -- Decompose T = S + P
  set S := D.traceRestriction.summandProjection T with hS_def
  set P := T - (S : Module.End k M) with hP_def
  have hT_add : T = (S : Module.End k M) + P := by rw [hP_def]; abel
  have hP_orth : P ∈ D.traceRestriction.orthogonalComplement := by
    show P ∈ D.traceRestriction.toPerfectRestrictionData.orthogonalComplement
    rw [PerfectRestrictionData.orthogonalComplement, LinearMap.mem_ker]
    simp only [hP_def, LinearMap.map_sub]
    rw [sub_eq_zero]
    have : S = D.traceRestriction.toPerfectRestrictionData.summandProjection T := hS_def
    rw [this]
    have h := PerfectRestrictionData.summandProjection_apply_summand D.traceRestriction.toPerfectRestrictionData (D.traceRestriction.toPerfectRestrictionData.summandProjection T)
    exact h.symm
  -- projector T = S
  have hProj_T : D.toOperatorData.projector T = (S : Module.End k M) := by
    have h1 : D.toOperatorData.projector = D.traceRestriction.toDirectSummandData.projector := rfl
    have h2 : D.traceRestriction.toDirectSummandData.summandProjection = D.traceRestriction.summandProjection :=
      PerfectRestrictionData.toDirectSummandData_summandProjection D.traceRestriction.toPerfectRestrictionData
    rw [h1]
    simp [DirectSummandData.projector, h2, hS_def]
    rfl
  rw [hProj_T]
  -- Need to show: (Adjoint X) S = projector ((Adjoint X) T)
  -- We have T = S + P, so (Adjoint X) T = (Adjoint X) S + (Adjoint X) P
  -- where (Adjoint X) S ∈ g and (Adjoint X) P ∈ g^⊥
  have hAdjoint_S_in_g : endomorphismAdjointAction k M (X : Module.End k M) (S : Module.End k M) ∈ D.g.toSubmodule := hstable S
  have hAdjoint_P_in_perp : endomorphismAdjointAction k M (X : Module.End k M) P ∈ D.traceRestriction.orthogonalComplement := hadj_stable P hP_orth
  -- (Adjoint X) T = (Adjoint X) S + (Adjoint X) P
  have hAdjoint_T : endomorphismAdjointAction k M (X : Module.End k M) T =
      endomorphismAdjointAction k M (X : Module.End k M) (S : Module.End k M) +
      endomorphismAdjointAction k M (X : Module.End k M) P := by
    rw [← LinearMap.map_add, hT_add]
  rw [hAdjoint_T]
  -- Need: (Adjoint X) S = projector ((Adjoint X) S + (Adjoint X) P)
  -- projector ((Adjoint X) S) = (Adjoint X) S since (Adjoint X) S ∈ g
  -- projector ((Adjoint X) P) = 0 since (Adjoint X) P ∈ g^⊥
  have hAdjoint_S_stable : D.toOperatorData.projector (endomorphismAdjointAction k M (X : Module.End k M) (S : Module.End k M)) =
      endomorphismAdjointAction k M (X : Module.End k M) (S : Module.End k M) := by
    have hY : (endomorphismAdjointAction k M (X : Module.End k M) (S : Module.End k M)) ∈ D.traceRestriction.g := hAdjoint_S_in_g
    have h1 : D.toOperatorData.projector = D.traceRestriction.toDirectSummandData.projector := rfl
    rw [h1]
    exact DirectSummandData.projector_apply_summand _ ⟨_, hY⟩
  have hAdjoint_P_zero : D.toOperatorData.projector (endomorphismAdjointAction k M (X : Module.End k M) P) = 0 := by
    have hZ : endomorphismAdjointAction k M (X : Module.End k M) P ∈ D.traceRestriction.orthogonalComplement := hAdjoint_P_in_perp
    have h2 : LinearMap.ker D.traceRestriction.toDirectSummandData.projector = D.traceRestriction.orthogonalComplement :=
      DirectSummandData.ker_projector _
    rw [← h2, LinearMap.mem_ker] at hZ
    rw [show D.toOperatorData.projector = D.traceRestriction.toDirectSummandData.projector from rfl]
    exact hZ
  rw [LinearMap.map_add, hAdjoint_S_stable, hAdjoint_P_zero, add_zero]

/-- **Actual target invariance of `π₀` in §3.2.** -/
theorem projectorOperatorAction_eq_zero (X : D.g) :
    projectorOperatorAction k M X D.toOperatorData.projector = 0 := by
  simp [projectorOperatorAction_apply]
  rw [projector_commutes_with_target_adjoint D X]
  simp

/-- **The actual Killing equivalence intertwines adjoint and negative
dual-adjoint actions, as asserted in §3.2.** -/
theorem actualKillingEquiv_adjoint_compatible (X Y : D.g) :
    D.killingEquiv ⁅X, Y⁆ =
      -(LieAlgebra.ad k D.g X).dualMap (D.killingEquiv Y) := by
  ext Z
  have heq1 : D.killingEquiv ⁅X, Y⁆ = D.killingEquiv.toLinearMap ⁅X, Y⁆ := rfl
  have heq2 : D.killingEquiv Y = D.killingEquiv.toLinearMap Y := rfl
  rw [heq1, heq2, D.killing_compatibility]
  rw [LinearMap.neg_apply, LinearMap.dualMap_apply]
  have hadj : (LieAlgebra.ad k D.g X) Z = ⁅X, Z⁆ := LieAlgebra.ad_apply k D.g X Z
  rw [hadj]
  have h := actualKillingForm_ad_invariant k D.g X Y Z
  linear_combination h

/-- **Pointwise formula for the extended actual Killing operator in §3.2.**
Both arguments are first projected to the target Lie algebra. -/
@[simp] theorem killingOperator_apply_formula
    (T U : Module.End k M) :
    D.toOperatorData.B T U =
      D.killingEquiv (D.traceRestriction.summandProjection T)
        (D.traceRestriction.summandProjection U) := by
  change D.killingEquiv
      (D.traceRestriction.toDirectSummandData.summandProjection T)
      (D.traceRestriction.toDirectSummandData.summandProjection U) = _
  change D.killingEquiv
      (D.traceRestriction.toPerfectRestrictionData.toDirectSummandData.summandProjection T)
      (D.traceRestriction.toPerfectRestrictionData.toDirectSummandData.summandProjection U) = _
  rw [D.traceRestriction.toPerfectRestrictionData.toDirectSummandData_summandProjection]
  rfl

/-- **Actual target invariance of the extended Killing operator `B` in
§3.2.** -/
theorem killingOperatorAction_eq_zero (X : D.g) :
    killingOperatorAction k M X D.toOperatorData.B = 0 := by
  ext T U
  simp [killingOperatorAction_apply, killingOperator_apply_formula]
  -- Goal: killingEquiv (proj T) (proj (U ∘ X)) - killingEquiv (proj T) (proj (X ∘ U)) -
  --       (killingEquiv (proj (X ∘ T)) (proj U) - killingEquiv (proj (T ∘ X)) (proj U)) = 0
  -- Use that proj([X, U]) = [X, proj U] from projector_commutes_with_target_adjoint
  -- Let T' = summandProjection T and U' = summandProjection U
  -- Note: D.traceRestriction.g = D.g.toSubmodule, so elements can be viewed as D.g
  set T' : D.g := ⟨D.traceRestriction.summandProjection T, (D.traceRestriction.summandProjection T).2⟩
  set U' : D.g := ⟨D.traceRestriction.summandProjection U, (D.traceRestriction.summandProjection U).2⟩ with hU'
  have h_comm := orthogonal_decomposition_ad_equivariant D X U
  simp only [endomorphismAdjointAction_apply] at h_comm
  -- h_comm : summandProjection (X ∘ U - U ∘ X) = X ∘ U' - U' ∘ X
  -- i.e., proj(X ∘ U) - proj(U ∘ X) = X ∘ U' - U' ∘ X
  have h_proj_comm_eq : (D.traceRestriction.summandProjection ((X : Module.End k M) ∘ₗ U) : Module.End k M) -
                        (D.traceRestriction.summandProjection (U ∘ₗ (X : Module.End k M)) : Module.End k M) =
                        (X : Module.End k M) ∘ₗ (U' : Module.End k M) - (U' : Module.End k M) ∘ₗ (X : Module.End k M) := by
    have := D.traceRestriction.summandProjection.map_sub ((X : Module.End k M) ∘ₗ U) (U ∘ₗ (X : Module.End k M))
    rw [this] at h_comm
    exact h_comm
  -- Similarly for T
  have h_comm_T := orthogonal_decomposition_ad_equivariant D X T
  simp only [endomorphismAdjointAction_apply] at h_comm_T
  have h_proj_comm_T_eq : (D.traceRestriction.summandProjection ((X : Module.End k M) ∘ₗ T) : Module.End k M) -
                          (D.traceRestriction.summandProjection (T ∘ₗ (X : Module.End k M)) : Module.End k M) =
                          (X : Module.End k M) ∘ₗ (T' : Module.End k M) - (T' : Module.End k M) ∘ₗ (X : Module.End k M) := by
    have := D.traceRestriction.summandProjection.map_sub ((X : Module.End k M) ∘ₗ T) (T ∘ₗ (X : Module.End k M))
    rw [this] at h_comm_T
    exact h_comm_T
  -- Define commutators
  set comm_XU : D.g := ⟨(X : Module.End k M) ∘ₗ (U' : Module.End k M) - ((U' : Module.End k M) ∘ₗ (X : Module.End k M)),
                        D.g.lie_mem X.2 U'.2⟩
  -- From h_proj_comm_eq: proj(X∘U) - proj(U∘X) = comm_XU
  have h_comm_XU : D.traceRestriction.summandProjection (X ∘ₗ U) - D.traceRestriction.summandProjection (U ∘ₗ X) = comm_XU := by
    apply Subtype.ext
    simp [comm_XU]
    exact h_proj_comm_eq
  -- Similarly for T
  set comm_XT : D.g := ⟨(X : Module.End k M) ∘ₗ (T' : Module.End k M) - ((T' : Module.End k M) ∘ₗ (X : Module.End k M)),
                        D.g.lie_mem X.2 T'.2⟩
  have h_comm_XT : D.traceRestriction.summandProjection (X ∘ₗ T) - D.traceRestriction.summandProjection (T ∘ₗ X) = comm_XT := by
    apply Subtype.ext
    simp [comm_XT]
    exact h_proj_comm_T_eq
  -- From h_comm_XU: proj(X∘U) - proj(U∘X) = comm_XU, so proj(U∘X) - proj(X∘U) = -comm_XU
  have h_UX : D.traceRestriction.summandProjection (U ∘ₗ X) - D.traceRestriction.summandProjection (X ∘ₗ U) = -comm_XU := by
    rw [← h_comm_XU]; abel
  -- Rewrite first two terms: killingEquiv T' (proj(U∘X)) - killingEquiv T' (proj(X∘U)) = killingEquiv T' (-comm_XU)
  have h_first : (D.killingEquiv T') (D.traceRestriction.summandProjection (U ∘ₗ X)) -
                 (D.killingEquiv T') (D.traceRestriction.summandProjection (X ∘ₗ U)) =
                 -(D.killingEquiv T') comm_XU := by
    rw [← LinearMap.map_sub]
    rw [h_UX]
    rw [LinearMap.map_neg]
  -- Rewrite last two terms: killingEquiv (proj(X∘T)) U' - killingEquiv (proj(T∘X)) U' = killingEquiv comm_XT U'
  have h_last : (D.killingEquiv (D.traceRestriction.summandProjection (X ∘ₗ T))) U' -
                (D.killingEquiv (D.traceRestriction.summandProjection (T ∘ₗ X))) U' =
                (D.killingEquiv comm_XT) U' := by
    have := congrArg (fun f => f U') (D.killingEquiv.map_sub (D.traceRestriction.summandProjection (X ∘ₗ T)) (D.traceRestriction.summandProjection (T ∘ₗ X)))
    rw [h_comm_XT] at this
    exact this.symm
  -- So goal becomes: -killingEquiv T' comm_XU - killingEquiv comm_XT U' = 0
  -- Note: D.traceRestriction.g = D.g.toSubmodule, so D.killingEquiv (D.traceRestriction.summandProjection T) = D.killingEquiv T'
  have key_T : D.killingEquiv (D.traceRestriction.summandProjection T) = D.killingEquiv T' := rfl
  have hU'_eq : U' = D.traceRestriction.summandProjection U := by simp [hU']
  -- rewriting the goal
  rw [key_T]
  rw [hU'_eq] at h_last
  rw [h_first, h_last]
  -- Now use actualKillingEquiv_adjoint_compatible: killingEquiv [X, T'] = -ad(X)* (killingEquiv T')
  -- i.e., killingEquiv comm_XT = - (ad X)* (killingEquiv T')
  have h_invar := actualKillingEquiv_adjoint_compatible D X T'
  -- Note: comm_XT = [X, T'] and comm_XU = [X, U']
  have h_commXT_eq : comm_XT = ⁅X, T'⁆ := rfl
  have h_commXU_eq : comm_XU = ⁅X, U'⁆ := rfl
  rw [h_commXT_eq, h_commXU_eq] at *
  -- h_invar: killingEquiv ⁅X, T'⁆ = -(ad X)* (killingEquiv T')
  -- Apply both sides to U': killingEquiv ⁅X, T'⁆ U' = -(killingEquiv T') ⁅X, U'⁆
  have h_invar' := congrArg (fun f => f U') h_invar
  simp at h_invar'
  -- h_invar' uses U' already, but the goal has mixed forms
  have h_eq : ∀ (f : Module.Dual k D.g), f (D.traceRestriction.summandProjection U) = f U' := by
    intro f; rfl
  rw [h_eq]
  rw [h_invar']
  ring

/-- **Inverse of an intertwining linear equivalence also intertwines the
oppositely oriented actions; this is the inverse step used for `B*` in §3.2.** -/
theorem equivariant_linearEquiv_inverse
    {U V : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V]
    (e : U ≃ₗ[k] V) (a : Module.End k U) (b : Module.End k V)
    (h : b.comp e.toLinearMap = e.toLinearMap.comp a) :
    a.comp e.symm.toLinearMap = e.symm.toLinearMap.comp b := by
  ext x
  have h' : ∀ y : U, b (e y) = e (a y) := fun y => by
    have := LinearMap.congr_fun h y
    simp at this
    exact this
  have key : b x = e (a (e.symm x)) := by
    conv_lhs => rw [← e.apply_symm_apply x, h' (e.symm x)]
  simp only [LinearMap.comp_apply]
  rw [key]
  have : e.symm (e (a (e.symm x))) = a (e.symm x) := e.symm_apply_apply _
  exact this.symm

/-- **Actual target invariance of the inverse extended Killing operator `B*`
in §3.2.** -/
theorem inverseKillingOperatorAction_eq_zero (X : D.g) :
    inverseKillingOperatorAction k M X D.toOperatorData.Bstar = 0 := by
  let A := endomorphismAdjointAction k M (X : Module.End k M)
  let C := dualEndomorphismAdjointAction k M (X : Module.End k M)
  let B := D.toOperatorData.B
  let Q := D.toOperatorData.Bstar
  let P := D.toOperatorData.projector
  have hB : C.comp B = B.comp A := by
    have h := D.killingOperatorAction_eq_zero X
    simpa [killingOperatorAction_apply, A, C, B] using!
      sub_eq_zero.mp (show C.comp B - B.comp A = 0 by simpa [A, C, B] using! h)
  have hQP : Q.comp B = P := by
    exact D.toOperatorData.toDerivedOperatorTensorData.Bstar_B_eq_projector
  have hBQ : B.comp Q =
      D.toOperatorData.toDerivedOperatorTensorData.directSummand.dualProjector := by
    exact D.toOperatorData.toDerivedOperatorTensorData.B_Bstar_eq_dualProjector
  have hAP : A.comp P = P.comp A := by
    exact D.projector_commutes_with_target_adjoint X
  have hCP : C.comp P.dualMap = P.dualMap.comp C := by
    ext f T
    simp only [LinearMap.comp_apply, C, dualEndomorphismAdjointAction_apply_apply,
      LinearMap.dualMap_apply]
    have hp := LinearMap.congr_fun hAP T
    exact congrArg (fun Z => -f Z) hp.symm
  have hBQ' : B.comp Q = P.dualMap := by
    rw [hBQ]
    exact D.toOperatorData.toDerivedOperatorTensorData.directSummand.dualProjector_eq_projector_dualMap
  have hPQ : P.comp Q = Q := by
    apply LinearMap.ext
    intro f
    change P (Q f) = Q f
    apply (D.toOperatorData.toDerivedOperatorTensorData.directSummand.projector_eq_self_iff
      (Q f)).2
    exact Submodule.coe_mem _
  have hQPdual : Q.comp P.dualMap = Q := by
    calc
      Q.comp P.dualMap = Q.comp (B.comp Q) := by rw [hBQ']
      _ = (Q.comp B).comp Q := rfl
      _ = P.comp Q := by rw [hQP]
      _ = Q := hPQ
  have hAQ : A.comp Q = Q.comp C := by
    calc
      A.comp Q = (A.comp P).comp Q := by
        rw [show (A.comp P).comp Q = A.comp (P.comp Q) from rfl, hPQ]
      _ = (P.comp A).comp Q := by rw [hAP]
      _ = P.comp (A.comp Q) := rfl
      _ = (Q.comp B).comp (A.comp Q) := by rw [hQP]
      _ = Q.comp ((B.comp A).comp Q) := rfl
      _ = Q.comp ((C.comp B).comp Q) := by rw [hB]
      _ = Q.comp (C.comp (B.comp Q)) := rfl
      _ = Q.comp (C.comp P.dualMap) := by rw [hBQ']
      _ = Q.comp (P.dualMap.comp C) := by rw [hCP]
      _ = (Q.comp P.dualMap).comp C := rfl
      _ = Q.comp C := by rw [hQPdual]
  rw [inverseKillingOperatorAction_apply]
  exact sub_eq_zero.mpr hAQ

end EndLieTraceKillingData
