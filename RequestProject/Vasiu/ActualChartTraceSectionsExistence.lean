import RequestProject.Vasiu.ActualChartTraceSectionsGeneric
import Mathlib.LinearAlgebra.Dimension.Free

/-! Basis-free actual whole-chart trace receiver. The finite basis is produced
once from the WHOLE chart algebra, and the resulting original section map
retains the exact canonical generic formula. No basis/freeness/comparison
hypothesis is added to the actual geometric input. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem exists_actualChartTraceSections
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = sX) (i j : Fin 2) (hij : i ≠ j) :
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
    letI : Module Γ(P1Proj K,U) Γ(sX.kaehler,W) :=
      Module.compHom _ (g.app U).hom
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField X.functionField,
    letI := hsep
    ∃ L : Γ(sX.kaehler,W) →ₗ[Γ(P1Proj K,U)] Γ((p1Struct K).kaehler,U),
      ∀ s : Γ(sX.kaehler,W),
        originalAffineGenericDifferential (p1Struct K) U hU (L s) =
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
  letI : Algebra K (P1Proj K).functionField :=
    (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  letI : IsScalarTower K (P1Proj K).functionField X.functionField :=
    dominantFunctionField_original_tower K sX (p1Struct K) g hg
  letI : Module.Finite (P1Proj K).functionField X.functionField :=
    finite_dominantFunctionFieldMap_finite g
  letI : Module Γ(P1Proj K,U) Γ(sX.kaehler,W) :=
    Module.compHom _ (g.app U).hom
  dsimp only
  intro hsep
  letI := hsep
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  have hff := whole_chart_finite_free K g i j hij
  letI : Module.Finite (Polynomial K) Γ(X,W) := hff.1
  letI : Module.Free (Polynomial K) Γ(X,W) := hff.2
  let b := Module.finBasis (Polynomial K) Γ(X,W)
  refine ⟨actualChartDifferentialTraceSections K sX g hg i j hij b, ?_⟩
  intro s
  exact actualChartDifferentialTraceSections_generic K sX g hg i j hij b hsep s

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.exists_actualChartTraceSections
