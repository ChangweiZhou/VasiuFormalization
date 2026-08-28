import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.PicardGroup
import RequestProject.Verified.FiniteFreeEndomorphismTensor

/-!
# Canonical tensor carriers for the source's three derived operators

This file packages the carrier spaces of the source's `π₀`, `B`, and `B*` as
ordinary two-factor tensor products.  It deliberately does not flatten their
four underlying `M`/`M*` factors into `MixedTensorComponent R M 2 2`, and makes
no infinitesimal-action compatibility claim.
-/

open TensorProduct

universe uR uM

variable (R : Type uR) (M : Type uM)
variable [CommRing R] [AddCommGroup M] [Module R M]
variable [Module.Free R M] [Module.Finite R M]

/-- Finite generation of the tensor model used to transport the source's endomorphism carrier. -/
noncomputable local instance endTensorFinite :
    Module.Finite R (TensorProduct R M (Module.Dual R M)) :=
  Module.Finite.tensorProduct R M (Module.Dual R M)

/-- Freeness of `End(M)` transported through the source's canonical tensor carrier. -/
noncomputable local instance endomorphismFree : Module.Free R (Module.End R M) :=
  Module.Free.of_equiv (endomorphismTensorEquiv R M)

/-- Finite generation of `End(M)` transported through the source's canonical tensor carrier. -/
noncomputable local instance endomorphismFinite : Module.Finite R (Module.End R M) :=
  Module.Finite.equiv (endomorphismTensorEquiv R M)

/-- **Canonical carrier of the source's projector `π₀`.**
This identifies an endomorphism of `End(M)` with `End(M) ⊗ End(M)*`. -/
noncomputable def projectorCarrierEquiv :
    (Module.End R M →ₗ[R] Module.End R M) ≃ₗ[R]
      TensorProduct R (Module.End R M) (Module.Dual R (Module.End R M)) :=
  (finiteFreeHomTensorEquiv R (Module.End R M) (Module.End R M)).symm

/-- **Canonical carrier of the source's Killing map `B`.**
This identifies `Hom(End(M),End(M)*)` with `End(M)* ⊗ End(M)*`. -/
noncomputable def killingCarrierEquiv :
    (Module.End R M →ₗ[R] Module.Dual R (Module.End R M)) ≃ₗ[R]
      TensorProduct R (Module.Dual R (Module.End R M))
        (Module.Dual R (Module.End R M)) :=
  (finiteFreeHomTensorEquiv R (Module.End R M)
    (Module.Dual R (Module.End R M))).symm

/-- **Canonical unsimplified carrier of the source's inverse Killing map `B*`.**
This records `Hom(End(M)*,End(M))` as `End(M) ⊗ End(M)**`. -/
noncomputable def inverseKillingCarrierEquiv :
    (Module.Dual R (Module.End R M) →ₗ[R] Module.End R M) ≃ₗ[R]
      TensorProduct R (Module.End R M)
        (Module.Dual R (Module.Dual R (Module.End R M))) :=
  (finiteFreeHomTensorEquiv R (Module.Dual R (Module.End R M))
    (Module.End R M)).symm

/-- **Reflexivity simplification of the source's inverse-Killing carrier.**
It canonically replaces the second `End(M)**` factor by `End(M)`. -/
noncomputable def inverseKillingEndTensorEquiv :
    (Module.Dual R (Module.End R M) →ₗ[R] Module.End R M) ≃ₗ[R]
      TensorProduct R (Module.End R M) (Module.End R M) :=
  (inverseKillingCarrierEquiv R M).trans
    (TensorProduct.congr (LinearEquiv.refl R (Module.End R M))
      (finiteFreeReflexivityEquiv R (Module.End R M)).symm)
