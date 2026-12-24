import RequestProject.Verified.TensorPowerLieAction

/-!
# Lie compatibility of mixed-tensor infinitesimal actions

This proves the bracket identity for the source's actual primal/dual Leibniz
action in §3.1 of `Vasiu_integral_models_streamlined.tex`, including vanishing
of cross commutators between the two tensor factors.
-/

universe uK uH uM uV
-- Mathlib v4.31: the commutator Lie ring on an associative ring is no longer a global instance.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace VasiuICM

variable {k : Type uK} {H : Type uH} {M : Type uM}
variable [CommRing k] [AddCommGroup M] [Module k M]

attribute [local instance 100] PiTensorProduct.instAddCommGroup

local instance mixedLieDualTensorPowerAddCommGroup (b : ℕ) :
    AddCommGroup (TensorPower k b (Module.Dual k M)) :=
  PiTensorProduct.instAddCommGroup

local instance mixedTensorComponentAddCommGroup (a b : ℕ) :
    AddCommGroup (MixedTensorComponent k M a b) :=
  TensorProduct.addCommGroup

/-- **Primal/dual cross commutation — §3.1.**  Acting on the primal tensor
factor commutes with acting on the dual tensor factor. -/
theorem mixedTensor_cross_commute (a b : ℕ)
    (P : Module.End k (TensorPower k a M))
    (Q : Module.End k (TensorPower k b (Module.Dual k M))) :
    ((LinearMap.rTensorHom (TensorPower k b (Module.Dual k M))) P).comp
        ((LinearMap.lTensorHom (TensorPower k a M)) Q) =
      ((LinearMap.lTensorHom (TensorPower k a M)) Q).comp
        ((LinearMap.rTensorHom (TensorPower k b (Module.Dual k M))) P) := by
  ext; simp

/-- Right tensoring an endomorphism preserves commutators. -/
theorem rTensorHom_lie {U V : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (P Q : Module.End k U) :
    ⁅LinearMap.rTensorHom V P, LinearMap.rTensorHom V Q⁆ =
      LinearMap.rTensorHom V ⁅P, Q⁆ := by
  -- Mathlib Dec 2026: `ext` stops at elements of the tensor product, so induct on them.
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [Module.End.lie_apply, TensorProduct.sub_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Left tensoring an endomorphism preserves commutators. -/
theorem lTensorHom_lie {U V : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (P Q : Module.End k V) :
    ⁅LinearMap.lTensorHom U P, LinearMap.lTensorHom U Q⁆ =
      LinearMap.lTensorHom U ⁅P, Q⁆ := by
  -- Mathlib Dec 2026: `ext` stops at elements of the tensor product, so induct on them.
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [Module.End.lie_apply, TensorProduct.tmul_sub]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Commutator of sums used in §3.1.**  If the two cross pairs of
endomorphisms commute, the commutator of the two sums is the sum of the two
diagonal commutators.  This is the generic additive identity underlying the
source's primal/dual mixed-tensor bracket calculation. -/
theorem lie_add_add_of_cross_commute
    {V : Type uV} [AddCommGroup V] [Module k V]
    (A B C D : Module.End k V)
    (hAD : A.comp D = D.comp A)
    (hBC : B.comp C = C.comp B) :
    ⁅A + B, C + D⁆ = ⁅A, C⁆ + ⁅B, D⁆ := by
  have hADzero : ⁅A, D⁆ = 0 := by
    rw [Ring.lie_def]
    change A.comp D - D.comp A = 0
    rw [hAD, sub_self]
  have hBCzero : ⁅B, C⁆ = 0 := by
    rw [Ring.lie_def]
    change B.comp C - C.comp B = 0
    rw [hBC, sub_self]
  rw [add_lie, lie_add, lie_add, hADzero, hBCzero]
  simp

-- Regression: the scalar and module universes are intentionally unequal.
example {K : Type uK} {V : Type uV} [CommRing K]
    [AddCommGroup V] [Module K V]
    (A B C D : Module.End K V)
    (hAD : A.comp D = D.comp A)
    (hBC : B.comp C = C.comp B) :
    ⁅A + B, C + D⁆ = ⁅A, C⁆ + ⁅B, D⁆ := by
  exact lie_add_add_of_cross_commute A B C D hAD hBC

set_option maxHeartbeats 800000

/-- **Mixed-tensor Lie identity — §3.1.**  The actual primal/dual Leibniz
action satisfies `D_[X,Y] = [D_X,D_Y]`. -/
theorem mixedTensorInfinitesimalAction_lie (a b : ℕ)
    (X Y : Module.End k M) :
    mixedTensorInfinitesimalAction a b ⁅X, Y⁆ =
      ⁅mixedTensorInfinitesimalAction a b X,
        mixedTensorInfinitesimalAction a b Y⁆ := by
  let PX := (LinearMap.rTensorHom (TensorPower k b (Module.Dual k M)))
    (tensorPowerInfinitesimalAction a X)
  let QX := (LinearMap.lTensorHom (TensorPower k a M))
    (dualTensorPowerInfinitesimalAction b X)
  let PY := (LinearMap.rTensorHom (TensorPower k b (Module.Dual k M)))
    (tensorPowerInfinitesimalAction a Y)
  let QY := (LinearMap.lTensorHom (TensorPower k a M))
    (dualTensorPowerInfinitesimalAction b Y)
  have hp : ⁅PX, PY⁆ =
      (LinearMap.rTensorHom (TensorPower k b (Module.Dual k M)))
        ⁅tensorPowerInfinitesimalAction a X,
          tensorPowerInfinitesimalAction a Y⁆ := by
    simpa [PX, PY] using!
      (rTensorHom_lie (V := TensorPower k b (Module.Dual k M))
        (tensorPowerInfinitesimalAction a X)
        (tensorPowerInfinitesimalAction a Y))
  have hq : ⁅QX, QY⁆ =
      (LinearMap.lTensorHom (TensorPower k a M))
        ⁅dualTensorPowerInfinitesimalAction b X,
          dualTensorPowerInfinitesimalAction b Y⁆ := by
    simpa [QX, QY] using!
      (lTensorHom_lie (U := TensorPower k a M)
        (V := TensorPower k b (Module.Dual k M))
        (dualTensorPowerInfinitesimalAction b X)
        (dualTensorPowerInfinitesimalAction b Y))
  have hsum : ⁅PX + QX, PY + QY⁆ = ⁅PX, PY⁆ + ⁅QX, QY⁆ := by
    apply lie_add_add_of_cross_commute
    · exact mixedTensor_cross_commute a b _ _
    · exact (mixedTensor_cross_commute a b _ _).symm
  simp only [mixedTensorInfinitesimalAction, LinearMap.add_apply,
    LinearMap.comp_apply]
  rw [tensorPowerInfinitesimalAction_lie,
    dualTensorPowerInfinitesimalAction_lie]
  rw [← hp, ← hq]
  exact hsum.symm

namespace AmbientLieRepresentation

variable [LieRing H] [LieAlgebra k H]

/-- **Mixed-tensor Lie representation — §3 and Lemma `lem:tangent`.**  This is
the genuine Lie representation induced from the source's ambient action on a
fixed mixed bidegree. -/
noncomputable def mixedTensorLieAction (A : AmbientLieRepresentation k H M)
    (a b : ℕ) : H →ₗ⁅k⁆ Module.End k (MixedTensorComponent k M a b) where
  toLinearMap := (mixedTensorInfinitesimalAction a b).comp A.action.toLinearMap
  map_lie' := by
    intro X Y
    change mixedTensorInfinitesimalAction a b (A.action ⁅X, Y⁆) = _
    rw [A.action_lie, mixedTensorInfinitesimalAction_lie]
    rfl

/-- **Bracket closure for one tensor stabilizer — §3 and Lemma
`lem:tangent`.**  If two ambient elements fix a supplied tensor, their bracket
fixes it as a consequence of the proved mixed-action bracket formula. -/
theorem tensorVariation_lie_of_both_stabilize
    (A : AmbientLieRepresentation k H M) {a b : ℕ}
    (s : MixedTensorComponent k M a b) (X Y : H)
    (hX : A.toAmbientLinearRepresentation.tensorVariation s X = 0)
    (hY : A.toAmbientLinearRepresentation.tensorVariation s Y = 0) :
    A.toAmbientLinearRepresentation.tensorVariation s ⁅X, Y⁆ = 0 := by
  rw [AmbientLinearRepresentation.tensorVariation_apply] at hX hY ⊢
  simp only [AmbientLinearRepresentation.mixedTensorAction] at hX hY ⊢
  rw [LinearMap.comp_apply] at hX hY ⊢
  have heq : (A.action.toLinearMap) ⁅X, Y⁆ = ⁅A.action.toLinearMap X, A.action.toLinearMap Y⁆ := A.action.map_lie X Y
  simp only [toAmbientLinearRepresentation] at *
  rw [heq, mixedTensorInfinitesimalAction_lie]
  have lie_eq : ∀ (f g : Module.End k (MixedTensorComponent k M a b)) (x : MixedTensorComponent k M a b),
      ⁅f, g⁆ x = f (g x) - g (f x) := by
    intros f g x
    rfl
  rw [lie_eq, hX, hY]
  simp

end AmbientLieRepresentation
end VasiuICM
