import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.TraceForm

/-!
# The actual Killing form

This file gives source-facing names to Mathlib's canonical Killing form and
records the trace-of-adjoint, symmetry, and invariance formulas required in
§3.2 and Proposition `prop:lie-recovery` of
`Vasiu_integral_models_streamlined.tex`.
-/

universe uK uL

noncomputable section

variable (k : Type uK) (L : Type uL) [CommRing k]
  [LieRing L] [LieAlgebra k L] [Module.Free k L] [Module.Finite k L]

/-- **Actual Killing form in §3.2 and Proposition `prop:lie-recovery`.**  This
is a thin source alias for Mathlib's canonical trace form of the adjoint
representation, oriented as a map `L → L*`. -/
noncomputable def actualKillingForm : L →ₗ[k] Module.Dual k L :=
  killingForm k L

/-- **Trace-of-adjoint formula for the actual Killing form in §3.2.** -/
@[simp] theorem actualKillingForm_apply (x y : L) :
    actualKillingForm k L x y =
      LinearMap.trace k L
        ((LieAlgebra.ad k L x).comp (LieAlgebra.ad k L y)) := by
  exact killingForm_apply_apply k L x y

/-- **Symmetry of the actual Killing form used in §3.2.** -/
theorem actualKillingForm_symmetric (x y : L) :
    actualKillingForm k L x y = actualKillingForm k L y x := by
  exact LieModule.traceForm_comm k L L x y

/-- **Actual Killing-form invariance used in §3.2.**  It is derived from the
adjoint Lie homomorphism and cyclicity of trace, not supplied as data. -/
theorem actualKillingForm_ad_invariant (x y z : L) :
    actualKillingForm k L ⁅x, y⁆ z +
      actualKillingForm k L y ⁅x, z⁆ = 0 := by
  change killingForm k L ⁅x, y⁆ z + killingForm k L y ⁅x, z⁆ = 0
  rw [LieModule.traceForm_apply_lie_apply' k L L]
  exact neg_add_cancel _

/-- **Adjoint representation underlying the actual Killing form in §3.2.** -/
noncomputable def lieSubalgebraAdjointRepresentation :=
  LieAlgebra.ad k L

/-- **Application formula for the adjoint representation in §3.2.** -/
@[simp] theorem lieSubalgebraAdjointRepresentation_apply (x y : L) :
    lieSubalgebraAdjointRepresentation k L x y = ⁅x, y⁆ := by
  exact LieAlgebra.ad_apply k L x y
