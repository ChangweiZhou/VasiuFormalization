import RequestProject.Vasiu.OriginalDifferentialSheafTraceExistence

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A named OUTPUT predicate for the exact original global differential trace
and every whole-chart generic formula. It introduces no assumption. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

def OriginalDifferentialSheafTraceOutput
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = sX) :
    letI := p1_isIntegral K
    letI : Algebra K (P1Proj K).functionField :=
      (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    letI := dominantFunctionField_original_tower K sX (p1Struct K) g hg
    letI := finite_dominantFunctionFieldMap_finite g
    Algebra.IsSeparable (P1Proj K).functionField X.functionField → Prop :=
    letI := p1_isIntegral K
    letI : Algebra K (P1Proj K).functionField :=
      (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    letI := dominantFunctionField_original_tower K sX (p1Struct K) g hg
    letI := finite_dominantFunctionFieldMap_finite g
    fun hsep =>
    letI := hsep
    ∃ T : (Scheme.Modules.pushforward g).obj sX.kaehler ⟶ (p1Struct K).kaehler,
      ∀ (i j : Fin 2) (hij : i ≠ j),
      let U := Proj.basicOpen (P1Grading K) (Xc i)
      let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos
      letI : Nonempty U := chart_nonempty K i j hij
      letI : Nonempty (g ⁻¹ᵁ U) := nonempty_chart_preimage K g i j hij
      ∀ s : Γ(sX.kaehler,g ⁻¹ᵁ U),
        originalAffineGenericDifferential (p1Struct K) U hU
          (pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler T U s) =
        FieldDifferentialTrace.traceDifferential K (P1Proj K).functionField X.functionField
          (originalAffineGenericDifferential sX (g ⁻¹ᵁ U) (hU.preimage g) s)

theorem originalDifferentialSheafTraceOutput_produced
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = sX) :
    letI := p1_isIntegral K
    letI : Algebra K (P1Proj K).functionField :=
      (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    letI := dominantFunctionField_original_tower K sX (p1Struct K) g hg
    letI := finite_dominantFunctionFieldMap_finite g
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField X.functionField,
      OriginalDifferentialSheafTraceOutput K sX g hg hsep := by

  letI := p1_isIntegral K
  letI : Algebra K (P1Proj K).functionField :=
    (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  letI := dominantFunctionField_original_tower K sX (p1Struct K) g hg
  letI := finite_dominantFunctionFieldMap_finite g
  intro hsep
  letI := hsep
  exact exists_originalDifferentialSheafTrace K sX g hg hsep

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.originalDifferentialSheafTraceOutput_produced
