import RequestProject.Conditional.LinearizedTensorEquations

/-!
# Families of linearized Hodge tensor equations

This file refines the linearized equation used in Lemma `lem:tangent` of
`Vasiu_integral_models_streamlined.tex` to the finite/indexed family occurring
in the source.  The simultaneous equation takes values in the dependent product
of the individual equation targets.  Its kernel is proved to be the
intersection of the individual kernels, so the earlier single-map interface is
derived rather than supplied.
-/

universe uK uH uI uE

namespace VasiuICM

variable {k : Type uK} {H : Type uH}
variable [Field k] [AddCommGroup H] [Module k H]
variable (g q : Submodule k H)

/-- **Family of infinitesimal tensor equations in Lemma `lem:tangent`.**

For each tensor index `i`, `equation i` is the derivative of the condition that
that tensor retain Hodge type.  Each equation annihilates the Siegel parabolic.
The final field is the source's substantive smooth-stabilizer assertion in its
precise simultaneous form: the vectors satisfying every tensor equation are
exactly `𝔤 + 𝔮`.  No combined equation, quotient equation, range equality, or
tangent equivalence is stored. -/
structure LinearizedTensorFamilyData (ι : Type uI) where
  EquationTarget : ι → Type uE
  targetAddCommGroup : (i : ι) → AddCommGroup (EquationTarget i)
  targetModule : (i : ι) → Module k (EquationTarget i)
  equation : (i : ι) →
    let _ := targetAddCommGroup i
    let _ := targetModule i
    H →ₗ[k] EquationTarget i
  parabolic_annihilated : ∀ i,
    let _ := targetAddCommGroup i
    let _ := targetModule i
    q ≤ LinearMap.ker (equation i)
  common_kernel_eq_tensorLie_sup_parabolic :
    let _ := fun i => targetAddCommGroup i
    let _ := fun i => targetModule i
    (⨅ i, LinearMap.ker (equation i)) = g ⊔ q

namespace LinearizedTensorFamilyData

variable {g q : Submodule k H} {ι : Type uI}

attribute [local instance] LinearizedTensorFamilyData.targetAddCommGroup
attribute [local instance] LinearizedTensorFamilyData.targetModule

/-- **Simultaneous linearized tensor equation in Lemma `lem:tangent`.**
It evaluates every individual infinitesimal Hodge-tensor equation at once. -/
noncomputable def simultaneousEquation
    (D : LinearizedTensorFamilyData g q ι) :
    H →ₗ[k] ((i : ι) → D.EquationTarget i) :=
  LinearMap.pi D.equation

/-- The simultaneous equation evaluates componentwise as the corresponding
individual tensor equation. -/
@[simp] theorem simultaneousEquation_apply
    (D : LinearizedTensorFamilyData g q ι) (x : H) (i : ι) :
    D.simultaneousEquation x i = D.equation i x := by
  rfl

/-- **Kernel of the simultaneous tensor equation in Lemma `lem:tangent`.**
The common zero locus is the intersection of the kernels of all individual
linearized Hodge-tensor equations. -/
theorem ker_simultaneousEquation
    (D : LinearizedTensorFamilyData g q ι) :
    LinearMap.ker D.simultaneousEquation =
      ⨅ i, LinearMap.ker (D.equation i) := by
  simp [simultaneousEquation]
  exact LinearMap.ker_pi _

/-- Every parabolic tangent direction is annihilated by the simultaneous
linearized tensor equation. -/
theorem parabolic_annihilated_simultaneous
    (D : LinearizedTensorFamilyData g q ι) :
    q ≤ LinearMap.ker D.simultaneousEquation := by
  intro x hx
  simp [simultaneousEquation, LinearMap.mem_ker]
  funext i
  exact LinearMap.mem_ker.mp (D.parabolic_annihilated i hx)

/-- **Single-equation interface derived from the tensor family in Lemma
`lem:tangent`.**  The target is the dependent product of individual targets,
and its prequotient kernel identity is proved from the common-kernel field. -/
noncomputable def toLinearizedTensorEquationData
    (D : LinearizedTensorFamilyData g q ι) :
    LinearizedTensorEquationData g q where
  EquationTarget := (i : ι) → D.EquationTarget i
  targetAddCommGroup := Pi.addCommGroup
  targetModule := Pi.module ι (fun i => D.EquationTarget i) k
  equation := D.simultaneousEquation
  parabolic_annihilated := D.parabolic_annihilated_simultaneous
  kernel_eq_tensorLie_sup_parabolic := by
    rw [D.ker_simultaneousEquation]
    exact D.common_kernel_eq_tensorLie_sup_parabolic

/-- **Quotient-kernel calculation for a family of Hodge tensor equations in
Lemma `lem:tangent`.**  After descending the simultaneous equation through the
Siegel parabolic, its kernel is exactly the image of the tensor-stabilizer Lie
algebra. -/
theorem tensorFamilyEquationOnAmbientQuotient_ker
    (D : LinearizedTensorFamilyData g q ι) :
    let E := D.toLinearizedTensorEquationData
    let _ := E.targetAddCommGroup
    let _ := E.targetModule
    LinearMap.ker E.tensorEquationOnAmbientQuotient =
      LinearMap.range (lieToAmbientQuotient g q) := by
  let E := D.toLinearizedTensorEquationData
  exact LinearizedTensorEquationData.tensorEquationOnAmbientQuotient_ker E

end LinearizedTensorFamilyData
end VasiuICM
