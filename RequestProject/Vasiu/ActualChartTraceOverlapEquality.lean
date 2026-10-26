import RequestProject.Vasiu.ChartTraceHomOverlapGeneric
import RequestProject.Vasiu.ProjectiveChartOverlapAffine
import RequestProject.Vasiu.ProjectiveAffineGenericSectionInjection

/-! Two actual chart-local trace morphisms agree on EVERY original overlap
section. Both formulas are the previously produced whole-chart formulas;
localization and target generic injectivity discharge the overlap obligation. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem actualChartTrace_overlap_eq
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = sX) (i j : Fin 2) (hij : i ≠ j)
    (φi : ((Scheme.Modules.pushforward g).obj sX.kaehler).restrict
        (Proj.basicOpen (P1Grading K) (Xc i)).ι ⟶
      (p1Struct K).kaehler.restrict (Proj.basicOpen (P1Grading K) (Xc i)).ι)
    (φj : ((Scheme.Modules.pushforward g).obj sX.kaehler).restrict
        (Proj.basicOpen (P1Grading K) (Xc j)).ι ⟶
      (p1Struct K).kaehler.restrict (Proj.basicOpen (P1Grading K) (Xc j)).ι) :
    letI := p1_isIntegral K
    let Ui := Proj.basicOpen (P1Grading K) (Xc i)
    let Uj := Proj.basicOpen (P1Grading K) (Xc j)
    let hi : IsAffineOpen Ui := Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos
    let hj : IsAffineOpen Uj := Proj.isAffineOpen_basicOpen _ _ (Xc_mem j) one_pos
    letI : Nonempty Ui := chart_nonempty K i j hij
    letI : Nonempty Uj := chart_nonempty K j i hij.symm
    letI : Nonempty (g ⁻¹ᵁ Ui) := nonempty_chart_preimage K g i j hij
    letI : Nonempty (g ⁻¹ᵁ Uj) := nonempty_chart_preimage K g j i hij.symm
    letI : Algebra K (P1Proj K).functionField :=
      (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    letI := dominantFunctionField_original_tower K sX (p1Struct K) g hg
    letI := finite_dominantFunctionFieldMap_finite g
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField X.functionField,
    letI := hsep
    (∀ s : Γ(sX.kaehler,g ⁻¹ᵁ Ui),
      originalAffineGenericDifferential (p1Struct K) Ui hi
        (openModuleHomApp _ _ Ui Ui φi le_rfl s) =
      FieldDifferentialTrace.traceDifferential K (P1Proj K).functionField X.functionField
        (originalAffineGenericDifferential sX (g ⁻¹ᵁ Ui) (hi.preimage g) s)) →
    (∀ s : Γ(sX.kaehler,g ⁻¹ᵁ Uj),
      originalAffineGenericDifferential (p1Struct K) Uj hj
        (openModuleHomApp _ _ Uj Uj φj le_rfl s) =
      FieldDifferentialTrace.traceDifferential K (P1Proj K).functionField X.functionField
        (originalAffineGenericDifferential sX (g ⁻¹ᵁ Uj) (hj.preimage g) s)) →
    ∀ s : Γ(sX.kaehler,g ⁻¹ᵁ (Ui ⊓ Uj)),
      openModuleHomApp _ _ Ui (Ui ⊓ Uj) φi inf_le_left s =
      openModuleHomApp _ _ Uj (Ui ⊓ Uj) φj inf_le_right s := by
  letI := p1_isIntegral K
  let Ui := Proj.basicOpen (P1Grading K) (Xc i)
  let Uj := Proj.basicOpen (P1Grading K) (Xc j)
  let hi : IsAffineOpen Ui := Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos
  let hj : IsAffineOpen Uj := Proj.isAffineOpen_basicOpen _ _ (Xc_mem j) one_pos
  letI : Nonempty Ui := chart_nonempty K i j hij
  letI : Nonempty Uj := chart_nonempty K j i hij.symm
  letI : Nonempty (g ⁻¹ᵁ Ui) := nonempty_chart_preimage K g i j hij
  letI : Nonempty (g ⁻¹ᵁ Uj) := nonempty_chart_preimage K g j i hij.symm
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
  intro hti htj s
  let hO : IsAffineOpen (Ui ⊓ Uj) := chart_overlap_isAffineOpen K i j hij
  letI : Nonempty ((Ui ⊓ Uj) : (P1Proj K).Opens) := chart_overlap_nonempty K i j hij
  letI : Nonempty (g ⁻¹ᵁ (Ui ⊓ Uj)) := nonempty_chart_overlap_preimage K g i j hij
  apply affineSubopen_genericDifferentialSection_injective K i j hij (Ui ⊓ Uj) inf_le_left hO
  exact (chartTraceHom_generic_on_overlap K sX g hg i j hij φi hsep hti
    (Ui ⊓ Uj) hO inf_le_left rfl s).trans
      (chartTraceHom_generic_on_overlap K sX g hg j i hij.symm φj hsep htj
        (Ui ⊓ Uj) hO inf_le_right (inf_comm Ui Uj) s).symm

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.actualChartTrace_overlap_eq
