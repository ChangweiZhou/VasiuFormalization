import Mathlib.Algebra.EuclideanDomain.Field
import RequestProject.Verified.RawTensorActionFamilyCore
import RequestProject.Verified.RawLinearActionQuotient
import RequestProject.Conditional.LinearizedTensorEquations

/-!
# Quotient constructions for raw indexed infinitesimal tensor actions

This file continues the ring-general raw-action core with the field-valued
quotient constructions used in Lemma `lem:tangent`.
-/

universe uK uH uI uE
namespace VasiuICM
variable {k : Type uK} {H : Type uH}
variable [Field k] [AddCommGroup H] [Module k H]
namespace RawTensorActionFamilyData
variable {ι : Type uI}
attribute [local instance] RawTensorActionFamilyData.targetAddCommGroup
attribute [local instance] RawTensorActionFamilyData.targetModule

/-- **Parabolic tensor variation for Lemma `lem:tangent`.**  This is the image
of the parabolic under the simultaneous raw tensor action. -/
noncomputable def parabolicTensorVariation
    (D : RawTensorActionFamilyData (k := k) (H := H) ι) (q : Submodule k H) :
    Submodule k ((i : ι) → D.EquationTarget i) :=
  parabolicVariation D.simultaneousRawAction q

/-- **Tensor equation modulo parabolic variation in Lemma `lem:tangent`.**
Unlike the legacy equation, it does not assume that the raw action annihilates
the parabolic. -/
noncomputable def tensorEquationModuloParabolic
    (D : RawTensorActionFamilyData (k := k) (H := H) ι) (q : Submodule k H) :
    H ⧸ q →ₗ[k]
      ((i : ι) → D.EquationTarget i) ⧸ D.parabolicTensorVariation q :=
  rawActionOnAmbientQuotient D.simultaneousRawAction q

/-- Application of the quotient tensor equation to an ambient representative
in Lemma `lem:tangent`. -/
@[simp] theorem tensorEquationModuloParabolic_mk
    (D : RawTensorActionFamilyData (k := k) (H := H) ι)
    (q : Submodule k H) (x : H) :
    D.tensorEquationModuloParabolic q (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (D.simultaneousRawAction x) := by
  exact rawActionOnAmbientQuotient_mk D.simultaneousRawAction q x

/-- **Central raw-family kernel theorem for Lemma `lem:tangent`.**  The zero
locus modulo parabolic variation is exactly the image of the defined tensor
Lie algebra in the ambient quotient. -/
theorem tensorEquationModuloParabolic_ker
    (D : RawTensorActionFamilyData (k := k) (H := H) ι)
    (q : Submodule k H) :
    LinearMap.ker (D.tensorEquationModuloParabolic q) =
      LinearMap.range (lieToAmbientQuotient D.tensorLie q) := by
  exact rawActionOnAmbientQuotient_ker D.simultaneousRawAction q

/-- **Legacy single-equation compatibility for Lemma `lem:tangent`.**  Once the
target has been quotiented by parabolic variation, the resulting unquotiented
map annihilates `q`, and its `tensorLie + q` kernel identity is proved rather
than supplied. -/
noncomputable def toLinearizedTensorEquationDataModuloParabolic
    (D : RawTensorActionFamilyData (k := k) (H := H) ι)
    (q : Submodule k H) : LinearizedTensorEquationData D.tensorLie q where
  EquationTarget := ((i : ι) → D.EquationTarget i) ⧸ D.parabolicTensorVariation q
  targetAddCommGroup := inferInstance
  targetModule := inferInstance
  equation := (Submodule.mkQ (D.parabolicTensorVariation q)).comp D.simultaneousRawAction
  parabolic_annihilated := by
    dsimp
    intro x hx
    rw [LinearMap.mem_ker]
    exact Submodule.Quotient.mk_eq_zero _ |>.2 ⟨x, hx, rfl⟩
  kernel_eq_tensorLie_sup_parabolic := by
    exact ker_mkQ_parabolicVariation_comp D.simultaneousRawAction q

end RawTensorActionFamilyData
end VasiuICM
