import RequestProject.Vasiu.ActualChartDifferentialTraceSections
import RequestProject.Vasiu.ActualChartDifferentialTraceGeneric
import RequestProject.Vasiu.OriginalAffineGenericDifferential

/-! The regular trace into ORIGINAL target differential sections has the
canonical generic trace formula. All actions and squares are derived from the
same geometric map; no generic comparison is a hypothesis. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem actualChartDifferentialTraceSections_generic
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
      originalAffineGenericDifferential (p1Struct K) U hU
        (actualChartDifferentialTraceSections K sX g hg i j hij b s) =
      FieldDifferentialTrace.traceDifferential K (P1Proj K).functionField X.functionField
        (originalAffineGenericDifferential sX W hW s) := by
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
  letI : Algebra (Polynomial K) Γ(P1Proj K,U) :=
    (chartPolynomialAlgEquiv K i j hij).toRingHom.toAlgebra
  letI : IsScalarTower K (Polynomial K) Γ(P1Proj K,U) :=
    IsScalarTower.of_algebraMap_eq fun a => (chartPolynomialAlgEquiv K i j hij).commutes a |>.symm
  letI := (chartPolynomialFunctionFieldMap K i j hij).toAlgebra
  letI : IsScalarTower K (Polynomial K) (P1Proj K).functionField :=
    chartPolynomialFunctionField_original_tower K i j hij
  letI : IsScalarTower K Γ(P1Proj K,U) (P1Proj K).functionField :=
    originalSection_generic_tower K (p1Struct K) U hU
  letI : IsScalarTower K Γ(X,W) X.functionField :=
    originalSection_generic_tower K sX W hW
  letI : IsScalarTower (Polynomial K) Γ(P1Proj K,U) (P1Proj K).functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htrace := actualChartDifferentialTrace_generic K sX g hg i j hij b hsep s
  rw [actualChartDifferentialTraceSections_apply K sX g hg i j hij b s]
  change KaehlerDifferential.map K K Γ(P1Proj K,U) (P1Proj K).functionField
      ((affineKaehlerSectionsEquiv (p1Struct K) U hU).symm
        (affineKaehlerSectionsEquiv (p1Struct K) U hU
          (KaehlerDifferential.map K K (Polynomial K) Γ(P1Proj K,U)
            (actualChartDifferentialTrace K sX g hg i j hij b s)))) =
    FieldDifferentialTrace.traceDifferential K (P1Proj K).functionField X.functionField
      (KaehlerDifferential.map K K Γ(X,W) X.functionField
        ((affineKaehlerSectionsEquiv sX W hW).symm s))
  rw [LinearEquiv.symm_apply_apply, kaehlerMap_comp]
  exact htrace

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.actualChartDifferentialTraceSections_generic
