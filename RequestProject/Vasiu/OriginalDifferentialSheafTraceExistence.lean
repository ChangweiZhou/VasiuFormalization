import RequestProject.Vasiu.ActualChartTraceSectionsExistence
import RequestProject.Vasiu.ActualChartTraceOverlapEquality
import RequestProject.Vasiu.PushforwardHomSectionMap
import RequestProject.Vasiu.PushforwardDifferentialHomGluing
import RequestProject.Vasiu.ProjectiveLineTwoChartCover

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual global differential trace for the SAME finite map to the actual
projective line. Whole-chart traces are produced, canonically lifted to the
original module sheaves, shown equal on the actual overlap, and glued.
Both whole-chart formulas retain the canonical original function-field trace.
No basis, local Hom, overlap compatibility, or counit premise is supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem exists_originalDifferentialSheafTrace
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
  let U := U₀ K
  let V := U₁ K
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (Xc_mem 0) one_pos
  let hV : IsAffineOpen V := Proj.isAffineOpen_basicOpen _ _ (Xc_mem 1) one_pos
  letI : Nonempty U := chart_nonempty K 0 1 (by decide)
  letI : Nonempty V := chart_nonempty K 1 0 (by decide)
  letI : Nonempty (g ⁻¹ᵁ U) := nonempty_chart_preimage K g 0 1 (by decide)
  letI : Nonempty (g ⁻¹ᵁ V) := nonempty_chart_preimage K g 1 0 (by decide)
  letI : Module Γ(P1Proj K,U) Γ(sX.kaehler,g ⁻¹ᵁ U) := Module.compHom _ (g.app U).hom
  letI : Module Γ(P1Proj K,V) Γ(sX.kaehler,g ⁻¹ᵁ V) := Module.compHom _ (g.app V).hom
  obtain ⟨L₀,hL₀⟩ := exists_actualChartTraceSections K sX g hg 0 1 (by decide) hsep
  obtain ⟨L₁,hL₁⟩ := exists_actualChartTraceSections K sX g hg 1 0 (by decide) hsep
  let M := (Scheme.Modules.pushforward g).obj sX.kaehler
  let N := (p1Struct K).kaehler
  obtain ⟨φ₀,hφ₀⟩ := pushforwardDifferential_hasAffineOpenSectionLift sX g U hU N L₀
  obtain ⟨φ₁,hφ₁⟩ := pushforwardDifferential_hasAffineOpenSectionLift sX g V hV N L₁
  have ht₀ : ∀ s : Γ(sX.kaehler,g ⁻¹ᵁ U),
      originalAffineGenericDifferential (p1Struct K) U hU
        (openModuleHomApp M N U U φ₀ le_rfl s) =
      FieldDifferentialTrace.traceDifferential K (P1Proj K).functionField X.functionField
        (originalAffineGenericDifferential sX (g ⁻¹ᵁ U) (hU.preimage g) s) := by
    intro s
    rw [hφ₀, pushforwardSectionMap_apply]
    exact hL₀ s
  have ht₁ : ∀ s : Γ(sX.kaehler,g ⁻¹ᵁ V),
      originalAffineGenericDifferential (p1Struct K) V hV
        (openModuleHomApp M N V V φ₁ le_rfl s) =
      FieldDifferentialTrace.traceDifferential K (P1Proj K).functionField X.functionField
        (originalAffineGenericDifferential sX (g ⁻¹ᵁ V) (hV.preimage g) s) := by
    intro s
    rw [hφ₁, pushforwardSectionMap_apply]
    exact hL₁ s
  have hcompat : ∀ s : Γ(M,U ⊓ V),
      openModuleHomApp M N U (U ⊓ V) φ₀ inf_le_left s =
      openModuleHomApp M N V (U ⊓ V) φ₁ inf_le_right s :=
    actualChartTrace_overlap_eq K sX g hg 0 1 (by decide) φ₀ φ₁ hsep ht₀ ht₁
  let hO : IsAffineOpen (U ⊓ V) := chart_overlap_isAffineOpen K 0 1 (by decide)
  let T := gluePushforwardDifferentialHoms sX g N hO φ₀ φ₁ hcompat (P1_cover K)
  have hT₀ : ∀ s : Γ(sX.kaehler,g ⁻¹ᵁ U),
      originalAffineGenericDifferential (p1Struct K) U hU
        (pushforwardHomSectionMap g sX.kaehler N T U s) =
      FieldDifferentialTrace.traceDifferential K (P1Proj K).functionField X.functionField
        (originalAffineGenericDifferential sX (g ⁻¹ᵁ U) (hU.preimage g) s) := by
    intro s
    rw [pushforwardHomSectionMap_apply]
    change originalAffineGenericDifferential (p1Struct K) U hU
      (Scheme.Modules.Hom.app (gluePushforwardDifferentialHoms sX g N hO φ₀ φ₁ hcompat (P1_cover K)) U s) = _
    rw [gluePushforwardDifferentialHoms_top_left]
    exact ht₀ s
  have hT₁ : ∀ s : Γ(sX.kaehler,g ⁻¹ᵁ V),
      originalAffineGenericDifferential (p1Struct K) V hV
        (pushforwardHomSectionMap g sX.kaehler N T V s) =
      FieldDifferentialTrace.traceDifferential K (P1Proj K).functionField X.functionField
        (originalAffineGenericDifferential sX (g ⁻¹ᵁ V) (hV.preimage g) s) := by
    intro s
    rw [pushforwardHomSectionMap_apply]
    change originalAffineGenericDifferential (p1Struct K) V hV
      (Scheme.Modules.Hom.app (gluePushforwardDifferentialHoms sX g N hO φ₀ φ₁ hcompat (P1_cover K)) V s) = _
    rw [gluePushforwardDifferentialHoms_top_right]
    exact ht₁ s
  refine ⟨T, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact hT₀
  · exact hT₁
  · exact False.elim (hij rfl)

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.exists_originalDifferentialSheafTrace
