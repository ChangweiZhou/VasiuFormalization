import RequestProject.Vasiu.ChosenOriginalDifferentialSheafTrace
import RequestProject.Vasiu.ActualChartTraceSectionsGeneric
import RequestProject.Vasiu.ProjectiveAffineGenericSectionInjection

/-! The chosen SAME global trace equals the constructed regular trace on every
whole chart, by their proved generic formulas and original target injection. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem parameterMapDifferentialSheafTrace_chart
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = sX) (i j : Fin 2) (hij : i ≠ j)
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : letI := (chartPolynomialScalar K g i j hij).toAlgebra
      Module.Basis ι (Polynomial K) Γ(X, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))) :
    letI := p1_isIntegral K
    let U := Proj.basicOpen (P1Grading K) (Xc i)
    let W := g ⁻¹ᵁ U
    let hU : IsAffineOpen U :=
      Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos
    let hW : IsAffineOpen W := hU.preimage g
    letI : Nonempty U := chart_nonempty K i j hij
    letI : Nonempty W := nonempty_chart_preimage K g i j hij
    letI : Algebra K (P1Proj K).functionField :=
      (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    letI : IsScalarTower K (P1Proj K).functionField X.functionField :=
      dominantFunctionField_original_tower K sX (p1Struct K) g hg
    letI : Module.Finite (P1Proj K).functionField X.functionField :=
      finite_dominantFunctionFieldMap_finite g
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField X.functionField,
    letI := hsep
    ∀ s : Γ(sX.kaehler,W),
      pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler
        (parameterMapDifferentialSheafTrace K sX g hg hsep) U s =
      actualChartDifferentialTraceSections K sX g hg i j hij b s := by
  letI := p1_isIntegral K
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let W := g ⁻¹ᵁ U
  let hU : IsAffineOpen U :=
    Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos
  let hW : IsAffineOpen W := hU.preimage g
  letI : Nonempty U := chart_nonempty K i j hij
  letI : Nonempty W := nonempty_chart_preimage K g i j hij
  letI := (p1Struct K).sectionsAlgebra U
  letI := sX.sectionsAlgebra W
  letI : Algebra K (P1Proj K).functionField :=
    (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  letI : IsScalarTower K (P1Proj K).functionField X.functionField :=
    dominantFunctionField_original_tower K sX (p1Struct K) g hg
  letI : Module.Finite (P1Proj K).functionField X.functionField :=
    finite_dominantFunctionFieldMap_finite g
  dsimp only
  intro hsep
  letI := hsep
  intro s
  apply affineSubopen_genericDifferentialSection_injective K i j hij U le_rfl hU
  exact (parameterMapDifferentialSheafTrace_generic K sX g hg hsep i j hij s).trans
    (actualChartDifferentialTraceSections_generic K sX g hg i j hij b hsep s).symm

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.parameterMapDifferentialSheafTrace_chart
