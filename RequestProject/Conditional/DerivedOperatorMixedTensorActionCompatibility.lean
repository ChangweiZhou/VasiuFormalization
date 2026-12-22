import RequestProject.Conditional.DerivedOperatorMixedTensorBridge
import RequestProject.Conditional.MixedTensorRawActionFamily
import RequestProject.Verified.FiniteFreeHomTensorActionCompatibility
import RequestProject.Verified.FiniteFreeReflexivityActionCompatibility
import RequestProject.Verified.EndomorphismTensorActionCompatibility
import RequestProject.Verified.FourFactorTensorActionCompatibility
import RequestProject.Verified.TensorPowerTwoActionCompatibility

/-!
# Operator/mixed-tensor infinitesimal-action compatibility

This file proves the remaining carrier boundary in §3.2 of
`Vasiu_integral_models_streamlined.tex`: the canonical degree-`(2,2)` tensors attached
to `π₀`, `B`, and `B*` carry exactly the natural operator variations.  It proves no
target-Lie invariance, exact stabilizer recovery, admissibility, or reductivity claim.
-/

open TensorProduct
open VasiuICM

universe uK uM
variable (k : Type uK) (M : Type uM)
variable [CommRing k] [AddCommGroup M] [Module k M]
variable [Module.Free k M] [Module.Finite k M]

noncomputable local instance endTensorFiniteForActionCompatibility :
    Module.Finite k (TensorProduct k M (Module.Dual k M)) :=
  Module.Finite.tensorProduct k M (Module.Dual k M)
noncomputable local instance endomorphismFreeForActionCompatibility :
    Module.Free k (Module.End k M) :=
  Module.Free.of_equiv (endomorphismTensorEquiv k M)
noncomputable local instance endomorphismFiniteForActionCompatibility :
    Module.Finite k (Module.End k M) :=
  Module.Finite.equiv (endomorphismTensorEquiv k M)

/-- **Projector carrier equivariance required in §3.2.** -/
theorem projectorCarrierToMixedTensorEquiv_action_compatible
    (X : Module.End k M) (P : Module.End k M →ₗ[k] Module.End k M) :
    projectorCarrierToMixedTensorEquiv k M (projectorOperatorAction k M X P) =
      mixedTensorInfinitesimalAction 2 2 X
        (projectorCarrierToMixedTensorEquiv k M P) := by
  simp only [projectorCarrierToMixedTensorEquiv, LinearEquiv.trans_apply]
  -- Use finiteFreeHomTensorEquiv_symm_action_compatible to handle projectorCarrierEquiv
  have h1 := finiteFreeHomTensorEquiv_symm_action_compatible
    (H := Module.End k M) (rhoU := endomorphismAdjointAction k M) (rhoV := endomorphismAdjointAction k M)
    (X := X) (f := P)
  -- projectorCarrierEquiv = (finiteFreeHomTensorEquiv _ _ _).symm
  rw [show projectorCarrierEquiv k M = (finiteFreeHomTensorEquiv k (Module.End k M) (Module.End k M)).symm by rfl]
  simp only [projectorOperatorAction] at *
  rw [h1]
  -- Goal: show that the action passes through the equivalences
  -- We need a chain of compatibilities
  have h2 : ∀ z : TensorProduct k (Module.End k M) (Module.Dual k (Module.End k M)),
    (TensorProduct.congr (endomorphismToTensorEquiv k M) (dualEndomorphismTensorEquiv k M))
      ((homTensorInfinitesimalAction k (Module.End k M) (Module.End k M) (Module.End k M)
        (endomorphismAdjointAction k M) (endomorphismAdjointAction k M)) X z) =
    (tensorPairAction k (TensorProduct k M (Module.Dual k M)) (TensorProduct k (Module.Dual k M) M)
      (endomorphismTensorInfinitesimalAction k M X) (dualEndomorphismTensorInfinitesimalAction k M X))
      ((TensorProduct.congr (endomorphismToTensorEquiv k M) (dualEndomorphismTensorEquiv k M)) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b =>
      simp only [homTensorInfinitesimalAction, LinearMap.add_apply, LinearMap.comp_apply]
      show (TensorProduct.congr (endomorphismToTensorEquiv k M) (dualEndomorphismTensorEquiv k M))
        (LinearMap.rTensor (Module.Dual k (Module.End k M)) ((endomorphismAdjointAction k M) X) (a ⊗ₜ[k] b) +
         LinearMap.lTensor (Module.End k M) (dualInfinitesimalAction ((endomorphismAdjointAction k M) X)) (a ⊗ₜ[k] b)) = _
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.congr_tmul,
        LinearEquiv.map_add]
      have h_dual_eq : ∀ phi : Module.Dual k (Module.End k M),
        dualInfinitesimalAction ((endomorphismAdjointAction k M) X) phi = dualEndomorphismAdjointAction k M X phi := by
        intro phi; rfl
      simp only [h_dual_eq, endomorphismToTensorEquiv_adjoint, dualEndomorphismTensorEquiv_dualAdjoint]
      simp only [tensorPairAction, endomorphismTensorInfinitesimalAction,
        dualEndomorphismTensorInfinitesimalAction]
      rfl
    | add x y hx hy => simp [hx, hy]
  rw [h2]
  -- Rewrite RHS using groupedTensorToMixedTensorEquiv_action_compatible.symm
  rw [← groupedTensorToMixedTensorEquiv_action_compatible]
  -- Now use tensorFourOuterInnerEquiv_action_compatible
  -- We need: endoAction = tensorPairAction k M (Dual M) fA fB and dualAction = tensorPairAction k (Dual M) M fC fD
  -- Then LHS becomes tensorPairAction k M M fA fD and tensorPairAction k (Dual M) (Dual M) fB fC
  have h_endo : endomorphismTensorInfinitesimalAction k M X =
      tensorPairAction k M (Module.Dual k M) X (dualInfinitesimalAction X) := rfl
  have h_dual : dualEndomorphismTensorInfinitesimalAction k M X =
      tensorPairAction k (Module.Dual k M) M (dualInfinitesimalAction X) X := rfl
  rw [h_endo, h_dual]
  rw [tensorFourOuterInnerEquiv_action_compatible]
  exact (groupedTensorToMixedTensorEquiv k M).injective.eq_iff.mpr rfl

/-- **Killing carrier equivariance required in §3.2.** -/
theorem killingCarrierToMixedTensorEquiv_action_compatible
    (X : Module.End k M)
    (B : Module.End k M →ₗ[k] Module.Dual k (Module.End k M)) :
    killingCarrierToMixedTensorEquiv k M (killingOperatorAction k M X B) =
      mixedTensorInfinitesimalAction 2 2 X
        (killingCarrierToMixedTensorEquiv k M B) := by
  -- killingCarrierToMixedTensorEquiv = killingCarrierEquiv.trans
  --   ((TensorProduct.congr (dualEndomorphismTensorEquiv) (dualEndomorphismTensorEquiv)).trans
  --   ((tensorFourInterchangeEquiv ...).trans
  --   ((TensorProduct.comm ...).trans (groupedTensorToMixedTensorEquiv))))
  -- killingCarrierEquiv = (finiteFreeHomTensorEquiv _ _ _).symm
  simp only [killingCarrierToMixedTensorEquiv, LinearEquiv.trans_apply]
  -- Use finiteFreeHomTensorEquiv_symm_action_compatible to handle killingCarrierEquiv
  have h1 := finiteFreeHomTensorEquiv_symm_action_compatible
    (H := Module.End k M) (rhoU := endomorphismAdjointAction k M) (rhoV := dualEndomorphismAdjointAction k M)
    (X := X) (f := B)
  rw [show killingCarrierEquiv k M = (finiteFreeHomTensorEquiv k (Module.End k M) (Module.Dual k (Module.End k M))).symm by rfl]
  simp only [killingOperatorAction] at *
  rw [h1]
  -- Goal: show that the action passes through the equivalences
  -- We need a chain of compatibilities
  have h2 : ∀ z : TensorProduct k (Module.Dual k (Module.End k M)) (Module.Dual k (Module.End k M)),
    (TensorProduct.congr (dualEndomorphismTensorEquiv k M) (dualEndomorphismTensorEquiv k M))
      ((homTensorInfinitesimalAction k (Module.End k M) (Module.End k M) (Module.Dual k (Module.End k M))
        (endomorphismAdjointAction k M) (dualEndomorphismAdjointAction k M)) X z) =
    (tensorPairAction k (TensorProduct k (Module.Dual k M) M) (TensorProduct k (Module.Dual k M) M)
      (dualEndomorphismTensorInfinitesimalAction k M X) (dualEndomorphismTensorInfinitesimalAction k M X))
      ((TensorProduct.congr (dualEndomorphismTensorEquiv k M) (dualEndomorphismTensorEquiv k M)) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul l m =>
      simp only [homTensorInfinitesimalAction, LinearMap.add_apply, LinearMap.comp_apply]
      simp only [TensorProduct.congr_tmul, LinearEquiv.map_add]
      -- Use dualEndomorphismTensorEquiv_dualAdjoint
      have h_left : dualEndomorphismTensorEquiv k M (dualEndomorphismAdjointAction k M X l) =
        dualEndomorphismTensorInfinitesimalAction k M X (dualEndomorphismTensorEquiv k M l) :=
        dualEndomorphismTensorEquiv_dualAdjoint k M X l
      have h_right : dualEndomorphismTensorEquiv k M (dualEndomorphismAdjointAction k M X m) =
        dualEndomorphismTensorInfinitesimalAction k M X (dualEndomorphismTensorEquiv k M m) :=
        dualEndomorphismTensorEquiv_dualAdjoint k M X m
      simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      -- Need to show dualInfinitesimalAction ((endomorphismAdjointAction k M) X) = dualEndomorphismAdjointAction k M X
      have h_eq : dualInfinitesimalAction ((endomorphismAdjointAction k M) X) = dualEndomorphismAdjointAction k M X := rfl
      rw [h_eq, h_left, h_right]
    | add x y hx hy => simp [hx, hy]
  rw [h2]
  -- Rewrite RHS using groupedTensorToMixedTensorEquiv_action_compatible.symm
  rw [← groupedTensorToMixedTensorEquiv_action_compatible]
  -- Check if dualEndomorphismTensorInfinitesimalAction = tensorPairAction ...
  have h_dual : dualEndomorphismTensorInfinitesimalAction k M X =
      tensorPairAction k (Module.Dual k M) M (dualInfinitesimalAction X) X := rfl
  rw [h_dual]
  rw [tensorFourInterchangeEquiv_action_compatible]
  -- Use congr to reduce to showing the arguments are equal
  apply congr_arg (groupedTensorToMixedTensorEquiv k M)
  -- Now show the arguments are equal
  -- Apply tensorProductComm_action_compatible for the outer tensorPairAction
  have outer := tensorProductComm_action_compatible k (Module.Dual k M ⊗[k] Module.Dual k M) (M ⊗[k] M)
    (tensorPairAction k (Module.Dual k M) (Module.Dual k M) (dualInfinitesimalAction X) (dualInfinitesimalAction X))
    (tensorPairAction k M M X X)
  rw [outer]
  rfl

/-- **Inverse-Killing carrier equivariance required in §3.2.** -/
theorem inverseKillingCarrierToMixedTensorEquiv_action_compatible
    (X : Module.End k M)
    (Bstar : Module.Dual k (Module.End k M) →ₗ[k] Module.End k M) :
    inverseKillingCarrierToMixedTensorEquiv k M
        (inverseKillingOperatorAction k M X Bstar) =
      mixedTensorInfinitesimalAction 2 2 X
        (inverseKillingCarrierToMixedTensorEquiv k M Bstar) := by
  simp only [inverseKillingCarrierToMixedTensorEquiv, inverseKillingEndTensorEquiv,
    LinearEquiv.trans_apply]
  have h1 := finiteFreeHomTensorEquiv_symm_action_compatible
    (H := Module.End k M) (U := Module.Dual k (Module.End k M))
    (V := Module.End k M) (rhoU := dualEndomorphismAdjointAction k M)
    (rhoV := endomorphismAdjointAction k M) (X := X) (f := Bstar)
  rw [show inverseKillingCarrierEquiv k M =
    (finiteFreeHomTensorEquiv k (Module.Dual k (Module.End k M))
      (Module.End k M)).symm by rfl]
  simp only [inverseKillingOperatorAction] at *
  rw [h1]
  have h2 : ∀ z : TensorProduct k (Module.End k M)
      (Module.Dual k (Module.Dual k (Module.End k M))),
    (TensorProduct.congr (LinearEquiv.refl k (Module.End k M))
      (finiteFreeReflexivityEquiv k (Module.End k M)).symm)
      (homTensorInfinitesimalAction k (Module.End k M)
        (Module.Dual k (Module.End k M)) (Module.End k M)
        (dualEndomorphismAdjointAction k M) (endomorphismAdjointAction k M) X z) =
    tensorPairAction k (Module.End k M) (Module.End k M)
      (endomorphismAdjointAction k M X) (endomorphismAdjointAction k M X)
      ((TensorProduct.congr (LinearEquiv.refl k (Module.End k M))
        (finiteFreeReflexivityEquiv k (Module.End k M)).symm) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul T q =>
      simp only [homTensorInfinitesimalAction, LinearMap.add_apply,
        LinearMap.comp_apply]
      change (TensorProduct.congr (LinearEquiv.refl k (Module.End k M))
          (finiteFreeReflexivityEquiv k (Module.End k M)).symm)
          (((endomorphismAdjointAction k M X T) ⊗ₜ[k] q) +
            (T ⊗ₜ[k] dualInfinitesimalAction
              (dualEndomorphismAdjointAction k M X) q)) = _
      simp only [LinearEquiv.map_add, TensorProduct.congr_tmul]
      have hdd : dualInfinitesimalAction (dualEndomorphismAdjointAction k M X) q =
          dualInfinitesimalAction
            (dualInfinitesimalAction (endomorphismAdjointAction k M X)) q := by
        rfl
      rw [hdd, finiteFreeReflexivityEquiv_symm_doubleDual_action_compatible]
      rfl
    | add x y hx hy => simp [hx, hy]
  rw [h2]
  have h3 : ∀ z : TensorProduct k (Module.End k M) (Module.End k M),
    (TensorProduct.congr (endomorphismToTensorEquiv k M)
      (endomorphismToTensorEquiv k M))
      (tensorPairAction k (Module.End k M) (Module.End k M)
        (endomorphismAdjointAction k M X) (endomorphismAdjointAction k M X) z) =
    tensorPairAction k
      (TensorProduct k M (Module.Dual k M))
      (TensorProduct k M (Module.Dual k M))
      (endomorphismTensorInfinitesimalAction k M X)
      (endomorphismTensorInfinitesimalAction k M X)
      ((TensorProduct.congr (endomorphismToTensorEquiv k M)
        (endomorphismToTensorEquiv k M)) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul S T =>
      simp only [tensorPairAction_tmul, TensorProduct.congr_tmul,
        LinearEquiv.map_add, TensorProduct.congr_tmul]
      rw [endomorphismToTensorEquiv_adjoint,
        endomorphismToTensorEquiv_adjoint]
    | add x y hx hy => simp [hx, hy]
  rw [h3]
  rw [← groupedTensorToMixedTensorEquiv_action_compatible]
  have hendo : endomorphismTensorInfinitesimalAction k M X =
      tensorPairAction k M (Module.Dual k M) X (dualInfinitesimalAction X) := rfl
  rw [hendo, tensorFourInterchangeEquiv_action_compatible]
  rfl

namespace DerivedOperatorMixedTensors
variable {k M} (D : EndTraceKillingOperatorData k M)

/-- The actual projector tensor variation in §3.2 is its operator variation. -/
theorem projectorTensor_variation_eq_operatorVariation (X : Module.End k M) :
    mixedTensorInfinitesimalAction 2 2 X (projectorTensor D) =
      projectorCarrierToMixedTensorEquiv k M
        (projectorOperatorAction k M X D.projector) := by
  symm
  exact projectorCarrierToMixedTensorEquiv_action_compatible k M X D.projector

/-- The actual Killing tensor variation in §3.2 is its operator variation. -/
theorem killingTensor_variation_eq_operatorVariation (X : Module.End k M) :
    mixedTensorInfinitesimalAction 2 2 X (killingTensor D) =
      killingCarrierToMixedTensorEquiv k M (killingOperatorAction k M X D.B) := by
  symm
  exact killingCarrierToMixedTensorEquiv_action_compatible k M X D.B

/-- The actual inverse-Killing tensor variation in §3.2 is its operator variation. -/
theorem inverseKillingTensor_variation_eq_operatorVariation (X : Module.End k M) :
    mixedTensorInfinitesimalAction 2 2 X
        (inverseKillingTensor D) =
      inverseKillingCarrierToMixedTensorEquiv k M
        (inverseKillingOperatorAction k M X D.Bstar) := by
  symm
  exact inverseKillingCarrierToMixedTensorEquiv_action_compatible k M X D.Bstar

/-- Fixedness of the actual projector tensor is exactly its operator equation. -/
theorem projectorTensor_fixed_iff (X : Module.End k M) :
    mixedTensorInfinitesimalAction 2 2 X
        (projectorTensor D) = 0 ↔
      projectorOperatorAction k M X D.projector = 0 := by
  rw [projectorTensor_variation_eq_operatorVariation]
  exact (projectorCarrierToMixedTensorEquiv k M).map_eq_zero_iff

/-- Fixedness of the actual Killing tensor is exactly its operator equation. -/
theorem killingTensor_fixed_iff (X : Module.End k M) :
    mixedTensorInfinitesimalAction 2 2 X
        (killingTensor D) = 0 ↔
      killingOperatorAction k M X D.B = 0 := by
  rw [killingTensor_variation_eq_operatorVariation]
  exact (killingCarrierToMixedTensorEquiv k M).map_eq_zero_iff

/-- Fixedness of the actual inverse-Killing tensor is exactly its operator equation. -/
theorem inverseKillingTensor_fixed_iff (X : Module.End k M) :
    mixedTensorInfinitesimalAction 2 2 X
        (inverseKillingTensor D) = 0 ↔
      inverseKillingOperatorAction k M X D.Bstar = 0 := by
  rw [inverseKillingTensor_variation_eq_operatorVariation]
  exact (inverseKillingCarrierToMixedTensorEquiv k M).map_eq_zero_iff

end DerivedOperatorMixedTensors

/-- **Standard ambient representation used for the three equations in §3.2.** -/
noncomputable def standardAmbientLinearRepresentation :
    AmbientLinearRepresentation k (Module.End k M) M where
  action := LinearMap.id

/-- **Common-kernel formulation of the three actual equations in §3.2.**
This identifies formulations only; it does not identify the kernel with a target Lie algebra. -/
theorem mem_derivedOperatorFamily_stabilizer_iff
    (D : EndTraceKillingOperatorData k M) (X : Module.End k M) :
    X ∈ (DerivedOperatorMixedTensors.family D).infinitesimalStabilizer
        (standardAmbientLinearRepresentation k M) ↔
      projectorOperatorAction k M X D.projector = 0 ∧
      killingOperatorAction k M X D.B = 0 ∧
      inverseKillingOperatorAction k M X D.Bstar = 0 := by
  rw [MixedTensorFamily.mem_infinitesimalStabilizer_iff]
  constructor
  · intro h
    constructor
    · rw [← DerivedOperatorMixedTensors.projectorTensor_fixed_iff D X]
      have hSimpa := h 0
      simp [AmbientLinearRepresentation.tensorVariation,
        AmbientLinearRepresentation.mixedTensorAction,
        standardAmbientLinearRepresentation] at hSimpa ⊢
      exact hSimpa
    · constructor
      · rw [← DerivedOperatorMixedTensors.killingTensor_fixed_iff D X]
        simpa [AmbientLinearRepresentation.tensorVariation,
          AmbientLinearRepresentation.mixedTensorAction,
          standardAmbientLinearRepresentation] using! h 1
      · rw [← DerivedOperatorMixedTensors.inverseKillingTensor_fixed_iff D X]
        simpa [AmbientLinearRepresentation.tensorVariation,
          AmbientLinearRepresentation.mixedTensorAction,
          standardAmbientLinearRepresentation] using! h 2
  · rintro ⟨hP, hB, hQ⟩ i
    fin_cases i
    · simpa [AmbientLinearRepresentation.tensorVariation,
        AmbientLinearRepresentation.mixedTensorAction,
        standardAmbientLinearRepresentation] using!
        (DerivedOperatorMixedTensors.projectorTensor_fixed_iff D X).2 hP
    · simpa [AmbientLinearRepresentation.tensorVariation,
        AmbientLinearRepresentation.mixedTensorAction,
        standardAmbientLinearRepresentation] using!
        (DerivedOperatorMixedTensors.killingTensor_fixed_iff D X).2 hB
    · simpa [AmbientLinearRepresentation.tensorVariation,
        AmbientLinearRepresentation.mixedTensorAction,
        standardAmbientLinearRepresentation] using!
        (DerivedOperatorMixedTensors.inverseKillingTensor_fixed_iff D X).2 hQ

#print axioms killingCarrierToMixedTensorEquiv_action_compatible
#print axioms inverseKillingCarrierToMixedTensorEquiv_action_compatible
#print axioms DerivedOperatorMixedTensors.killingTensor_fixed_iff
#print axioms DerivedOperatorMixedTensors.inverseKillingTensor_fixed_iff
#print axioms mem_derivedOperatorFamily_stabilizer_iff
