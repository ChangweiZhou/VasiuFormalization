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

private theorem lift_chart_section_map
    (K : Type u) [Field K] {X : Scheme.{u}} (sX : X ⟶ Spec (.of K))
    (g : X ⟶ P1Proj K) [IsFinite g] (U : (P1Proj K).Opens) (hU : IsAffineOpen U) :
    letI : Module Γ(P1Proj K,U) Γ(sX.kaehler,g ⁻¹ᵁ U) := Module.compHom _ (g.app U).hom
    ∀ L : Γ(sX.kaehler,g ⁻¹ᵁ U) →ₗ[Γ(P1Proj K,U)] Γ((p1Struct K).kaehler,U),
      ∃ φ : ((Scheme.Modules.pushforward g).obj sX.kaehler).restrict U.ι ⟶
          (p1Struct K).kaehler.restrict U.ι,
        ∀ s : Γ(sX.kaehler,g ⁻¹ᵁ U),
          openModuleHomApp ((Scheme.Modules.pushforward g).obj sX.kaehler)
            (p1Struct K).kaehler U U φ le_rfl s = L s := by
  letI : Module Γ(P1Proj K,U) Γ(sX.kaehler,g ⁻¹ᵁ U) := Module.compHom _ (g.app U).hom
  intro L
  obtain ⟨φ, hφ⟩ := pushforwardDifferential_hasAffineOpenSectionLift sX g U hU (p1Struct K).kaehler L
  exact ⟨φ, fun s => hφ s⟩

private theorem glue_two_chart_homs
    (K : Type u) [Field K] {X : Scheme.{u}} (sX : X ⟶ Spec (.of K))
    (g : X ⟶ P1Proj K) [IsFinite g]
    (φ₀ : ((Scheme.Modules.pushforward g).obj sX.kaehler).restrict (U₀ K).ι ⟶
      (p1Struct K).kaehler.restrict (U₀ K).ι)
    (φ₁ : ((Scheme.Modules.pushforward g).obj sX.kaehler).restrict (U₁ K).ι ⟶
      (p1Struct K).kaehler.restrict (U₁ K).ι)
    (hcompat : ∀ s : Γ((Scheme.Modules.pushforward g).obj sX.kaehler, U₀ K ⊓ U₁ K),
      openModuleHomApp ((Scheme.Modules.pushforward g).obj sX.kaehler) (p1Struct K).kaehler
        (U₀ K) (U₀ K ⊓ U₁ K) φ₀ inf_le_left s =
      openModuleHomApp ((Scheme.Modules.pushforward g).obj sX.kaehler) (p1Struct K).kaehler
        (U₁ K) (U₀ K ⊓ U₁ K) φ₁ inf_le_right s) :
    ∃ T : (Scheme.Modules.pushforward g).obj sX.kaehler ⟶ (p1Struct K).kaehler,
      (∀ s : Γ(sX.kaehler, g ⁻¹ᵁ (U₀ K)),
        pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler T (U₀ K) s =
          openModuleHomApp ((Scheme.Modules.pushforward g).obj sX.kaehler) (p1Struct K).kaehler
            (U₀ K) (U₀ K) φ₀ le_rfl s) ∧
      (∀ s : Γ(sX.kaehler, g ⁻¹ᵁ (U₁ K)),
        pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler T (U₁ K) s =
          openModuleHomApp ((Scheme.Modules.pushforward g).obj sX.kaehler) (p1Struct K).kaehler
            (U₁ K) (U₁ K) φ₁ le_rfl s) := by
  have hO : IsAffineOpen (U₀ K ⊓ U₁ K) := chart_overlap_isAffineOpen K 0 1 (by decide)
  exact ⟨gluePushforwardDifferentialHoms sX g (p1Struct K).kaehler hO φ₀ φ₁ hcompat (P1_cover K),
    fun s => gluePushforwardDifferentialHoms_top_left sX g (p1Struct K).kaehler hO φ₀ φ₁ hcompat (P1_cover K) s,
    fun s => gluePushforwardDifferentialHoms_top_right sX g (p1Struct K).kaehler hO φ₀ φ₁ hcompat (P1_cover K) s⟩

private lemma fin2_cases : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide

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
  let hU₀ : IsAffineOpen (U₀ K) := Proj.isAffineOpen_basicOpen _ _ (Xc_mem 0) one_pos
  let hU₁ : IsAffineOpen (U₁ K) := Proj.isAffineOpen_basicOpen _ _ (Xc_mem 1) one_pos
  have hlift₀ := lift_chart_section_map K sX g (U₀ K) hU₀
  have hlift₁ := lift_chart_section_map K sX g (U₁ K) hU₁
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
  letI : Nonempty (U₀ K) := chart_nonempty K 0 1 (by decide)
  letI : Nonempty (U₁ K) := chart_nonempty K 1 0 (by decide)
  letI : Nonempty (g ⁻¹ᵁ (U₀ K)) := nonempty_chart_preimage K g 0 1 (by decide)
  letI : Nonempty (g ⁻¹ᵁ (U₁ K)) := nonempty_chart_preimage K g 1 0 (by decide)
  letI : Module Γ(P1Proj K, U₀ K) Γ(sX.kaehler, g ⁻¹ᵁ (U₀ K)) := Module.compHom _ (g.app (U₀ K)).hom
  letI : Module Γ(P1Proj K, U₁ K) Γ(sX.kaehler, g ⁻¹ᵁ (U₁ K)) := Module.compHom _ (g.app (U₁ K)).hom
  obtain ⟨L₀, hL₀⟩ := exists_actualChartTraceSections K sX g hg 0 1 (by decide) hsep
  obtain ⟨L₁, hL₁⟩ := exists_actualChartTraceSections K sX g hg 1 0 (by decide) hsep
  obtain ⟨φ₀, hφ₀⟩ := hlift₀ L₀
  obtain ⟨φ₁, hφ₁⟩ := hlift₁ L₁
  have ht₀ := fun s =>
    (congrArg (originalAffineGenericDifferential (p1Struct K) (U₀ K) hU₀) (hφ₀ s)).trans (hL₀ s)
  have ht₁ := fun s =>
    (congrArg (originalAffineGenericDifferential (p1Struct K) (U₁ K) hU₁) (hφ₁ s)).trans (hL₁ s)
  have hcompat := actualChartTrace_overlap_eq K sX g hg 0 1 (by decide) φ₀ φ₁ hsep ht₀ ht₁
  obtain ⟨T, hTl, hTr⟩ := glue_two_chart_homs K sX g φ₀ φ₁ hcompat
  refine ⟨T, ?_⟩
  intro i j hij
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · exact False.elim (hij rfl)
  · exact fun s =>
      (congrArg (originalAffineGenericDifferential (p1Struct K) (U₀ K) hU₀) (hTl s)).trans (ht₀ s)
  · exact fun s =>
      (congrArg (originalAffineGenericDifferential (p1Struct K) (U₁ K) hU₁) (hTr s)).trans (ht₁ s)
  · exact False.elim (hij rfl)

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.exists_originalDifferentialSheafTrace
