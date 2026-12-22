import RequestProject.Conditional.LinearizedTensorEquations

/-!
# Kodaira–Spencer range description of the Hodge-locus tangent space

This file formalizes the exact generic linear-algebra content used in Lemma
`lem:tangent` of `Vasiu_integral_models_streamlined.tex`: the tangent space of
the local Hodge locus maps injectively to the ambient Siegel tangent quotient,
and its image is exactly the image of the tensor-stabilizer Lie algebra.
-/

universe uK uH uT uAuxEq
-- uAuxEq: universe that Lean 4.28 added to the structure below automatically (Lean 4.31 needs it named).

namespace VasiuICM

variable {k : Type uK} [Field k]
variable {AmbientLie : Type uH} [AddCommGroup AmbientLie] [Module k AmbientLie]
variable (TensorLie SiegelParabolicLie : Submodule k AmbientLie)
variable (SourceTangent : Type uT) [AddCommGroup SourceTangent] [Module k SourceTangent]

attribute [local instance] LinearizedTensorEquationData.targetAddCommGroup
attribute [local instance] LinearizedTensorEquationData.targetModule

/-- **Kodaira–Spencer range data in Lemma `lem:tangent`.**

This derived compatibility interface records that the actual tangent space of
the Hodge locus injects into the ambient Siegel tangent quotient with the exact
image of `TensorLie`.  The preferred source-faithful input is now
`HodgeLocusRawTensorActionData`, from which this range equality and the
underlying `TensorLie` are derived rather than assumed.  It stores neither a tangent equivalence nor surjectivity onto the
full ambient quotient. -/
structure HodgeLocusTangentRangeData where
  kodairaSpencer : SourceTangent →ₗ[k] AmbientLie ⧸ SiegelParabolicLie
  kodairaSpencer_injective : Function.Injective kodairaSpencer
  kodairaSpencer_range :
    LinearMap.range kodairaSpencer =
      LinearMap.range (lieToAmbientQuotient TensorLie SiegelParabolicLie)

/-- **Legacy linearized-tensor-equation compatibility input for Lemma `lem:tangent`.**

The actual Kodaira–Spencer map is injective, while its tangent image is cut out
by a genuine descended linearized tensor equation.  The equation datum proves
that the latter kernel is the image of `TensorLie`; no exact Kodaira–Spencer
range equality or tangent equivalence is stored. -/
structure HodgeLocusTensorEquationData where
  kodairaSpencer : SourceTangent →ₗ[k] AmbientLie ⧸ SiegelParabolicLie
  kodairaSpencer_injective : Function.Injective kodairaSpencer
  tensorEquations :
    LinearizedTensorEquationData.{uK, uH, uAuxEq} TensorLie SiegelParabolicLie
  tangent_cut_out_by_tensor_equations :
    let _ := tensorEquations.targetAddCommGroup
    let _ := tensorEquations.targetModule
    LinearMap.range kodairaSpencer =
      LinearMap.ker tensorEquations.tensorEquationOnAmbientQuotient

namespace HodgeLocusTensorEquationData

variable {TensorLie SiegelParabolicLie SourceTangent}

/-- **Derived exact Kodaira–Spencer range equality in Lemma `lem:tangent`.**
It follows by combining the tangent-space tensor equations with the generic
quotient-kernel calculation. -/
theorem kodairaSpencer_range
    (D : HodgeLocusTensorEquationData TensorLie SiegelParabolicLie SourceTangent) :
    LinearMap.range D.kodairaSpencer =
      LinearMap.range (lieToAmbientQuotient TensorLie SiegelParabolicLie) := by
  rw [D.tangent_cut_out_by_tensor_equations]
  exact D.tensorEquations.tensorEquationOnAmbientQuotient_ker

/-- **Derived direct-range interface for Lemma `lem:tangent`.**

This constructor makes the older compatibility structure available without
accepting its exact range equality as primitive source geometry. -/
noncomputable def toHodgeLocusTangentRangeData
    (D : HodgeLocusTensorEquationData TensorLie SiegelParabolicLie SourceTangent) :
    HodgeLocusTangentRangeData TensorLie SiegelParabolicLie SourceTangent where
  kodairaSpencer := D.kodairaSpencer
  kodairaSpencer_injective := D.kodairaSpencer_injective
  kodairaSpencer_range := D.kodairaSpencer_range

end HodgeLocusTensorEquationData

namespace HodgeLocusTangentRangeData

variable {TensorLie SiegelParabolicLie SourceTangent}

/-- **Source tangent space identified with the range of the actual
Kodaira–Spencer map in Lemma `lem:tangent`.**  This is derived solely from the
stored injectivity assertion. -/
noncomputable def sourceEquivRange
    (D : HodgeLocusTangentRangeData TensorLie SiegelParabolicLie SourceTangent) :
    SourceTangent ≃ₗ[k] LinearMap.range D.kodairaSpencer :=
  LinearEquiv.ofInjective D.kodairaSpencer D.kodairaSpencer_injective

/-- The source-to-range equivalence evaluates to the actual Kodaira–Spencer
image from Lemma `lem:tangent`. -/
@[simp] theorem sourceEquivRange_apply
    (D : HodgeLocusTangentRangeData TensorLie SiegelParabolicLie SourceTangent)
    (x : SourceTangent) :
    (D.sourceEquivRange x : AmbientLie ⧸ SiegelParabolicLie) = D.kodairaSpencer x :=
  rfl

/-- **Derived source tangent identification in Lemma `lem:tangent`.**

The injective Kodaira–Spencer map identifies the source with its range, the
range equation transports this to the image of `TensorLie`, and the first
isomorphism theorem identifies that image with
`TensorLie/(TensorLie ∩ SiegelParabolicLie)`. -/
noncomputable def sourceTangentEquivLieQuotient
    (D : HodgeLocusTangentRangeData TensorLie SiegelParabolicLie SourceTangent) :
    SourceTangent ≃ₗ[k]
      LieQuotientTangentModel TensorLie SiegelParabolicLie :=
  (D.sourceEquivRange.trans
    (LinearEquiv.ofEq _ _ D.kodairaSpencer_range)).trans
      (lieQuotientEquivRange TensorLie SiegelParabolicLie).symm

/-- **Commuting range formula for the derived identification in Lemma
`lem:tangent`.**  After applying the canonical first-isomorphism-theorem map,
the derived quotient class is exactly the ambient Kodaira–Spencer image. -/
@[simp] theorem sourceTangentEquivLieQuotient_apply
    (D : HodgeLocusTangentRangeData TensorLie SiegelParabolicLie SourceTangent)
    (x : SourceTangent) :
    ((lieQuotientEquivRange TensorLie SiegelParabolicLie)
      (D.sourceTangentEquivLieQuotient x) :
        AmbientLie ⧸ SiegelParabolicLie) = D.kodairaSpencer x := by
  simp [sourceTangentEquivLieQuotient, sourceEquivRange]

/-- The source tangent identification derived from the range statement in
Lemma `lem:tangent` is bijective. -/
theorem sourceTangentEquivLieQuotient_bijective
    (D : HodgeLocusTangentRangeData TensorLie SiegelParabolicLie SourceTangent) :
    Function.Bijective D.sourceTangentEquivLieQuotient :=
  D.sourceTangentEquivLieQuotient.bijective

end HodgeLocusTangentRangeData
end VasiuICM
