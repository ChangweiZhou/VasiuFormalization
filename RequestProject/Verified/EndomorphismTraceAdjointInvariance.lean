import RequestProject.Verified.BasedEndomorphismTracePairing
import RequestProject.Verified.EndomorphismAdjointAction

/-!
# Adjoint invariance of the endomorphism trace pairing

This file proves the cyclic-trace identity used for the three degree-four
operators in §3.2 and Proposition `prop:lie-recovery` of
`Vasiu_integral_models_streamlined.tex`.  The statements are basis-free.
-/

universe uK uM

variable (k : Type uK) (M : Type uM) [CommRing k]
  [AddCommGroup M] [Module k M] [Module.Free k M] [Module.Finite k M]

/-- **Trace-pairing invariance used in §3.2.**  For ambient endomorphisms,
`Tr([X,T]U) + Tr(T[X,U]) = 0`. -/
theorem endomorphismTracePairing_ad_invariant
    (X T U : Module.End k M) :
    endomorphismTracePairing (R := k) (M := M)
        (endomorphismAdjointAction k M X T) U +
      endomorphismTracePairing (R := k) (M := M) T
        (endomorphismAdjointAction k M X U) = 0 := by
  simp [endomorphismTracePairing_apply, endomorphismAdjointAction_apply]
  simp [LinearMap.comp_sub]
  rw [show (X ∘ₗ T) ∘ₗ U = X * T * U from rfl]
  rw [show (T ∘ₗ X) ∘ₗ U = T * X * U from rfl]
  rw [show T ∘ₗ (X ∘ₗ U) = T * X * U from rfl]
  rw [show T ∘ₗ (U ∘ₗ X) = T * U * X from rfl]
  rw [mul_assoc X T U]
  rw [LinearMap.trace_mul_comm k X (T * U)]
  ring

/-- **Skew-adjoint rearrangement used in §3.2.**  Moving an ambient adjoint
action across the trace pairing introduces a minus sign. -/
theorem trace_adjoint_left_eq_neg_right
    (X T U : Module.End k M) :
    endomorphismTracePairing (R := k) (M := M)
        (endomorphismAdjointAction k M X T) U =
      -endomorphismTracePairing (R := k) (M := M) T
        (endomorphismAdjointAction k M X U) := by
  have h := endomorphismTracePairing_ad_invariant k M X T U
  linear_combination h

/-- **Orthogonality transport used in Proposition `prop:lie-recovery`.**  If
`T` pairs trivially with every member of an adjoint-stable submodule, then so
does `[X,T]`. -/
theorem trace_orthogonal_adjoint_closed
    (X T : Module.End k M) (g : Submodule k (Module.End k M))
    (hstable : ∀ Y : g, endomorphismAdjointAction k M X Y ∈ g)
    (hT : ∀ Y : g,
      endomorphismTracePairing (R := k) (M := M) T Y = 0) :
    ∀ Y : g,
      endomorphismTracePairing (R := k) (M := M)
        (endomorphismAdjointAction k M X T) Y = 0 := by
  intro Y
  have hadj : endomorphismAdjointAction k M X (Y : Module.End k M) ∈ g := hstable Y
  have hTadj := hT ⟨_, hadj⟩
  simp [endomorphismTracePairing_apply] at hTadj
  have hinv := endomorphismTracePairing_ad_invariant k M X T Y
  simp [endomorphismTracePairing_apply] at hinv
  rw [hTadj] at hinv
  simp at hinv
  simp [endomorphismTracePairing_apply]
  convert hinv using 1