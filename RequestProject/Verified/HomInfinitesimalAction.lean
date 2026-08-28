import RequestProject.Verified.EndomorphismAdjointAction

/-!
# Infinitesimal actions on Hom spaces

This file formalizes the natural action on a Hom space and its three specializations
for `π₀`, `B`, and `B*` in §3.2 of `Vasiu_integral_models_streamlined.tex`.
-/

universe uK uH uU uV

variable (k : Type uK) [CommRing k]
variable (H : Type uH) [AddCommGroup H] [Module k H]
variable (U : Type uU) [AddCommGroup U] [Module k U]
variable (V : Type uV) [AddCommGroup V] [Module k V]

/-- **Natural Hom-space action used in §3.2.**  For actions `ρU,ρV`, it sends
`X,f` to `ρV(X) ∘ f - f ∘ ρU(X)`. -/
noncomputable def homInfinitesimalAction
    (rhoU : H →ₗ[k] Module.End k U) (rhoV : H →ₗ[k] Module.End k V) :
    H →ₗ[k] Module.End k (U →ₗ[k] V) where
  toFun X :=
    { toFun := fun f => (rhoV X).comp f - f.comp (rhoU X)
      map_add' := by intro f g; ext u; simp; abel
      map_smul' := by intro c f; ext u; simp [smul_sub] }
  map_add' := by intro X Y; ext f u; simp; abel
  map_smul' := by intro c X; ext f u; simp [smul_sub]

/-- Operator formula for the natural Hom action in §3.2. -/
@[simp] theorem homInfinitesimalAction_apply
    (rhoU : H →ₗ[k] Module.End k U) (rhoV : H →ₗ[k] Module.End k V)
    (X : H) (f : U →ₗ[k] V) :
    homInfinitesimalAction k H U V rhoU rhoV X f =
      (rhoV X).comp f - f.comp (rhoU X) := by rfl

/-- Pointwise formula for the natural Hom action in §3.2. -/
@[simp] theorem homInfinitesimalAction_apply_apply
    (rhoU : H →ₗ[k] Module.End k U) (rhoV : H →ₗ[k] Module.End k V)
    (X : H) (f : U →ₗ[k] V) (u : U) :
    homInfinitesimalAction k H U V rhoU rhoV X f u =
      rhoV X (f u) - f (rhoU X u) := by rfl

variable (M : Type uU) [AddCommGroup M] [Module k M]

/-- **Operator action on the projector `π₀` in §3.2.** -/
noncomputable def projectorOperatorAction :
    Module.End k M →ₗ[k] Module.End k (Module.End k M →ₗ[k] Module.End k M) :=
  homInfinitesimalAction k (Module.End k M) (Module.End k M) (Module.End k M)
    (endomorphismAdjointAction k M) (endomorphismAdjointAction k M)

/-- **Operator action on the Killing map `B` in §3.2.** -/
noncomputable def killingOperatorAction :
    Module.End k M →ₗ[k] Module.End k
      (Module.End k M →ₗ[k] Module.Dual k (Module.End k M)) :=
  homInfinitesimalAction k (Module.End k M) (Module.End k M)
    (Module.Dual k (Module.End k M))
    (endomorphismAdjointAction k M) (dualEndomorphismAdjointAction k M)

/-- **Operator action on the inverse Killing map `B*` in §3.2.** -/
noncomputable def inverseKillingOperatorAction :
    Module.End k M →ₗ[k] Module.End k
      (Module.Dual k (Module.End k M) →ₗ[k] Module.End k M) :=
  homInfinitesimalAction k (Module.End k M)
    (Module.Dual k (Module.End k M)) (Module.End k M)
    (dualEndomorphismAdjointAction k M) (endomorphismAdjointAction k M)

/-- Literal commutator formula for the projector variation in §3.2. -/
@[simp] theorem projectorOperatorAction_apply (X : Module.End k M)
    (P : Module.End k M →ₗ[k] Module.End k M) :
    projectorOperatorAction k M X P =
      (endomorphismAdjointAction k M X).comp P -
        P.comp (endomorphismAdjointAction k M X) := by rfl

/-- Literal formula for the Killing-map variation in §3.2. -/
@[simp] theorem killingOperatorAction_apply (X : Module.End k M)
    (B : Module.End k M →ₗ[k] Module.Dual k (Module.End k M)) :
    killingOperatorAction k M X B =
      (dualEndomorphismAdjointAction k M X).comp B -
        B.comp (endomorphismAdjointAction k M X) := by rfl

/-- Literal formula for the inverse-Killing variation in §3.2. -/
@[simp] theorem inverseKillingOperatorAction_apply (X : Module.End k M)
    (Bstar : Module.Dual k (Module.End k M) →ₗ[k] Module.End k M) :
    inverseKillingOperatorAction k M X Bstar =
      (endomorphismAdjointAction k M X).comp Bstar -
        Bstar.comp (dualEndomorphismAdjointAction k M X) := by rfl
