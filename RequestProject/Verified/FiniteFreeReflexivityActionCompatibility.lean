import RequestProject.Verified.FiniteFreeReflexivity
import RequestProject.Verified.TensorPowerInfinitesimalAction

/-!
# Finite-free reflexivity and infinitesimal actions

This file proves the canonical double-contragredient compatibility needed to simplify
the inverse-Killing carrier in §3.2 of `Vasiu_integral_models_streamlined.tex`.
-/

universe uK uU

open VasiuICM

variable (k : Type uK) (U : Type uU)
variable [CommRing k] [AddCommGroup U] [Module k U]
variable [Module.Free k U] [Module.Finite k U]

/-- **Double-contragredient/reflexivity compatibility required by the inverse-Killing
carrier in §3.2.** Canonical evaluation intertwines an action with its twice-negative
dual action. -/
theorem finiteFreeReflexivityEquiv_doubleDual_action_compatible
    (f : Module.End k U) (u : U) :
    finiteFreeReflexivityEquiv k U (f u) =
      dualInfinitesimalAction (dualInfinitesimalAction f)
        (finiteFreeReflexivityEquiv k U u) := by
  apply LinearMap.ext
  intro l
  simp [finiteFreeReflexivityEquiv, dualInfinitesimalAction_apply_apply]

/-- **Inverse orientation of the reflexivity compatibility required in §3.2.** -/
theorem finiteFreeReflexivityEquiv_symm_doubleDual_action_compatible
    (f : Module.End k U) (q : Module.Dual k (Module.Dual k U)) :
    (finiteFreeReflexivityEquiv k U).symm
      (dualInfinitesimalAction (dualInfinitesimalAction f) q) =
      f ((finiteFreeReflexivityEquiv k U).symm q) := by
  apply (finiteFreeReflexivityEquiv k U).injective
  rw [finiteFreeReflexivityEquiv_doubleDual_action_compatible,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

#print axioms finiteFreeReflexivityEquiv_doubleDual_action_compatible
#print axioms finiteFreeReflexivityEquiv_symm_doubleDual_action_compatible
