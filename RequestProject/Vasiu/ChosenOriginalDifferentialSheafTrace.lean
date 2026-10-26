import RequestProject.Vasiu.OriginalDifferentialSheafTraceOutput

/-! Choose the produced global trace ONCE for the supplied SAME g and hsep.
No new parameter map or frame is chosen; all chart formulas are retained. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

def parameterMapDifferentialSheafTrace
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = sX) :
    letI := p1_isIntegral K
    letI : Algebra (P1Proj K).functionField X.functionField :=
      (dominantFunctionFieldMap g).hom.toAlgebra
    Algebra.IsSeparable (P1Proj K).functionField X.functionField →
      ((Scheme.Modules.pushforward g).obj sX.kaehler ⟶ (p1Struct K).kaehler) := by
  letI := p1_isIntegral K
  letI : Algebra (P1Proj K).functionField X.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  intro hsep
  exact Classical.choose (originalDifferentialSheafTraceOutput_produced K sX g hg hsep)

theorem parameterMapDifferentialSheafTrace_generic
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
    letI := hsep
      ∀ (i j : Fin 2) (hij : i ≠ j),
      let U := Proj.basicOpen (P1Grading K) (Xc i)
      let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos
      letI : Nonempty U := chart_nonempty K i j hij
      letI : Nonempty (g ⁻¹ᵁ U) := nonempty_chart_preimage K g i j hij
      ∀ s : Γ(sX.kaehler,g ⁻¹ᵁ U),
        originalAffineGenericDifferential (p1Struct K) U hU
          (pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler
            (parameterMapDifferentialSheafTrace K sX g hg hsep) U s) =
        FieldDifferentialTrace.traceDifferential K (P1Proj K).functionField X.functionField
          (originalAffineGenericDifferential sX (g ⁻¹ᵁ U) (hU.preimage g) s) := by

  letI := p1_isIntegral K
  letI : Algebra K (P1Proj K).functionField :=
    (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  letI := dominantFunctionField_original_tower K sX (p1Struct K) g hg
  letI := finite_dominantFunctionFieldMap_finite g
  dsimp only
  intro hsep
  letI := hsep
  exact Classical.choose_spec (originalDifferentialSheafTraceOutput_produced K sX g hg hsep)

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.parameterMapDifferentialSheafTrace
#print axioms VasiuICM.ProjectiveLine.parameterMapDifferentialSheafTrace_generic
