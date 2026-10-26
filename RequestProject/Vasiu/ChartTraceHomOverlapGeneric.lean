import RequestProject.Vasiu.OpenTraceHomGenericLocalization
import RequestProject.Vasiu.ProjectiveChartCoordinateGenericNonzero
import RequestProject.Vasiu.ActualChartTraceSectionsExistence

/-! The literal chart-intersection formula, obtained by transporting the whole
principal-open predicate, not a dependent equality rewrite through fixed actions. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem chartTraceHom_generic_on_overlap
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = sX) (i j : Fin 2) (hij : i ≠ j)
    (φ : ((Scheme.Modules.pushforward g).obj sX.kaehler).restrict
        (Proj.basicOpen (P1Grading K) (Xc i)).ι ⟶
      (p1Struct K).kaehler.restrict (Proj.basicOpen (P1Grading K) (Xc i)).ι) :
    letI := p1_isIntegral K
    let U := Proj.basicOpen (P1Grading K) (Xc i)
    let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos
    letI : Nonempty U := chart_nonempty K i j hij
    letI : Nonempty (g ⁻¹ᵁ U) := nonempty_chart_preimage K g i j hij
    letI : Algebra K (P1Proj K).functionField :=
      (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    letI := dominantFunctionField_original_tower K sX (p1Struct K) g hg
    letI := finite_dominantFunctionFieldMap_finite g
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField X.functionField,
    letI := hsep
    (∀ s : Γ(sX.kaehler,g ⁻¹ᵁ U),
      originalAffineGenericDifferential (p1Struct K) U hU
        (openModuleHomApp _ _ U U φ le_rfl s) =
      FieldDifferentialTrace.traceDifferential K (P1Proj K).functionField X.functionField
        (originalAffineGenericDifferential sX (g ⁻¹ᵁ U) (hU.preimage g) s)) →
    ∀ (V : (P1Proj K).Opens) (hVa : IsAffineOpen V) (hVU : V ≤ U)
      [Nonempty V] [Nonempty (g ⁻¹ᵁ V)],
      V = U ⊓ Proj.basicOpen (P1Grading K) (Xc j) →
    ∀ s : Γ(sX.kaehler,g ⁻¹ᵁ V),
      originalAffineGenericDifferential (p1Struct K) V hVa
        (openModuleHomApp _ _ U V φ hVU s) =
      FieldDifferentialTrace.traceDifferential K (P1Proj K).functionField X.functionField
        (originalAffineGenericDifferential sX (g ⁻¹ᵁ V) (hVa.preimage g) s) := by
  letI := p1_isIntegral K
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos
  letI : Nonempty U := chart_nonempty K i j hij
  letI : Nonempty (g ⁻¹ᵁ U) := nonempty_chart_preimage K g i j hij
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
  intro htop V hVa hVU hVnon hWVnon heq
  have he : V = (P1Proj K).basicOpen
      (chartPolynomialRingEquiv K i j hij Polynomial.X) :=
    heq.trans (chart_coordinate_basicOpen K i j hij).symm
  clear heq
  subst V
  letI : Nonempty ((P1Proj K).basicOpen
      (chartPolynomialRingEquiv K i j hij Polynomial.X)) := hVnon
  letI : Nonempty (g ⁻¹ᵁ (P1Proj K).basicOpen
      (chartPolynomialRingEquiv K i j hij Polynomial.X)) := hWVnon
  exact openTraceHom_generic_on_basicOpen K sX (p1Struct K) g hg U hU
    (chartPolynomialRingEquiv K i j hij Polynomial.X)
    (chart_coordinate_generic_ne_zero K i j hij) φ htop

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.chartTraceHom_generic_on_overlap
