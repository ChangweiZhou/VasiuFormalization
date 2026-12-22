import RequestProject.Conditional.LieQuotientTangentModel

/-!
# Linearized tensor equations on the ambient tangent quotient

This file formalizes the linear-algebra kernel calculation used in Lemma
`lem:tangent` of `Vasiu_integral_models_streamlined.tex`: an infinitesimal
tensor equation annihilating the Siegel parabolic descends to the ambient
quotient, and its kernel there is the image of the tensor-stabilizer Lie
algebra when its prequotient kernel is `TensorLie ⊔ SiegelParabolicLie`.
-/

universe uK uH uE

namespace VasiuICM

variable {k : Type uK} {H : Type uH}
variable [Field k] [AddCommGroup H] [Module k H]
variable (g q : Submodule k H)

/-- **Linearized tensor-equation input for Lemma `lem:tangent`.**

`equation` is the derivative of the condition that the chosen tensors retain
Hodge type.  The parabolic acts trivially on tangent classes, and the final
field is the exact infinitesimal assertion that its solutions in the ambient
Lie algebra are `𝔤 + 𝔮`.  No quotient map, quotient kernel, range equality, or
tangent equivalence is stored. -/
structure LinearizedTensorEquationData where
  EquationTarget : Type uE
  targetAddCommGroup : AddCommGroup EquationTarget
  targetModule : Module k EquationTarget
  equation : let _ := targetAddCommGroup; let _ := targetModule
    H →ₗ[k] EquationTarget
  parabolic_annihilated : let _ := targetAddCommGroup; let _ := targetModule
    q ≤ LinearMap.ker equation
  kernel_eq_tensorLie_sup_parabolic : let _ := targetAddCommGroup
    let _ := targetModule
    LinearMap.ker equation = g ⊔ q

namespace LinearizedTensorEquationData

variable {g q}

attribute [local instance] LinearizedTensorEquationData.targetAddCommGroup
attribute [local instance] LinearizedTensorEquationData.targetModule

/-- **Descended linearized tensor equation in Lemma `lem:tangent`.**

The equation is well-defined on the ambient Siegel tangent quotient because
it annihilates the parabolic Lie algebra. -/
noncomputable def tensorEquationOnAmbientQuotient
    (D : LinearizedTensorEquationData g q) :
    H ⧸ q →ₗ[k] D.EquationTarget :=
  q.liftQ D.equation D.parabolic_annihilated

/-- The descended tensor equation evaluates on a quotient class by applying
the original infinitesimal tensor equation to any representative. -/
@[simp] theorem tensorEquationOnAmbientQuotient_mk
    (D : LinearizedTensorEquationData g q) (x : H) :
    D.tensorEquationOnAmbientQuotient (Submodule.Quotient.mk x) = D.equation x := by
  rfl

/-- **Elementwise kernel criterion for the linearized equations in Lemma
`lem:tangent`.**  A represented ambient tangent class solves the descended
equations exactly when its representative lies in `𝔤 + 𝔮`. -/
theorem mem_ker_tensorEquationOnAmbientQuotient_iff
    (D : LinearizedTensorEquationData g q) (x : H) :
    Submodule.Quotient.mk x ∈ LinearMap.ker D.tensorEquationOnAmbientQuotient ↔
      x ∈ g ⊔ q := by
  rw [LinearMap.mem_ker, tensorEquationOnAmbientQuotient_mk,
    ← D.kernel_eq_tensorLie_sup_parabolic]
  exact Iff.rfl

/-- **Elementwise range criterion for the Lie image in Lemma `lem:tangent`.**
A represented ambient tangent class lies in the image of `𝔤` exactly when its
representative lies in `𝔤 + 𝔮`. -/
theorem mem_range_lieToAmbientQuotient_iff (x : H) :
    Submodule.Quotient.mk x ∈ LinearMap.range (lieToAmbientQuotient g q) ↔
      x ∈ g ⊔ q := by
  unfold lieToAmbientQuotient
  simp [Submodule.Quotient.eq]
  constructor <;> intro h
  · obtain ⟨a, ha, haz⟩ := h
    rw [Submodule.mem_sup]
    exact ⟨a, ha, x - a, by simpa [sub_eq_neg_add] using! q.neg_mem haz⟩
  · rw [Submodule.mem_sup] at h
    obtain ⟨y, hy, z, hz, hx⟩ := h
    refine ⟨y, hy, ?_⟩
    rw [show y - x = -z by rw [← hx]; simp]
    exact q.neg_mem hz

/-- **Quotient-kernel calculation for the linearized tensor equations in
Lemma `lem:tangent`.**

If the solutions of the prequotient equations are exactly `𝔤 + 𝔮`, then the
kernel after passage to the ambient tangent quotient `𝔥/𝔮` is exactly the
image of `𝔤 → 𝔥/𝔮`.  This is proved from the actual descended quotient map,
without dimension counting. -/
theorem tensorEquationOnAmbientQuotient_ker
    (D : LinearizedTensorEquationData g q) :
    LinearMap.ker D.tensorEquationOnAmbientQuotient =
      LinearMap.range (lieToAmbientQuotient g q) := by
  ext ⟨x⟩
  show Submodule.Quotient.mk x ∈ D.tensorEquationOnAmbientQuotient.ker ↔
       Submodule.Quotient.mk x ∈ (lieToAmbientQuotient g q).range
  rw [mem_ker_tensorEquationOnAmbientQuotient_iff D x, mem_range_lieToAmbientQuotient_iff x]

end LinearizedTensorEquationData
end VasiuICM
