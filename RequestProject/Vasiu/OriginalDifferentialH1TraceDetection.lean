import RequestProject.Vasiu.OriginalOverlapResidueDetection
import RequestProject.Vasiu.ParameterMapNumericalDifferentialTrace

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Detection of native original differential H1 by the actual numerical trace.
This does not assert injectivity of the module-Ext forgetful comparison. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine

theorem originalDifferentialH1_eq_zero_of_trace_zero
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
    (ω : Γ(A.hom.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = A.hom) :
    letI := A.carrier_isIntegral_of_field_of_relativeDimensionOne
    letI := p1_isIntegral K
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    letI : HasExt.{u} (Sheaf (_root_.Opens.grothendieckTopology A.carrier) AddCommGrpCat.{u}) :=
      abelianSheaf_hasExt A.carrier.toTopCat
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField A.carrier.functionField,
    ∀ α : (((SheafOfModules.toSheaf.{u} A.carrier.ringCatSheaf).obj A.hom.kaehler).H' 1 ⊤),
      parameterMapDifferentialH1Trace K A.hom g hg hsep α = 0 → α = 0 := by
  letI := A.carrier_isIntegral_of_field_of_relativeDimensionOne
  letI := p1_isIntegral K
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  letI : HasExt.{u} (Sheaf (_root_.Opens.grothendieckTopology A.carrier) AddCommGrpCat.{u}) :=
    abelianSheaf_hasExt A.carrier.toTopCat
  intro hsep α hα
  obtain ⟨c,rfl⟩ := originalDifferentialMayerVietorisClass_surjective A.hom
    (g ⁻¹ᵁ U₀ K) (g ⁻¹ᵁ U₁ K) (finite_preimage_standardCharts K g).2.2
    (finite_preimage_standardCharts K g).1 (finite_preimage_standardCharts K g).2.1 α
  rw [parameterMapDifferentialH1Trace_apply_class] at hα
  exact (originalDifferentialMayerVietorisClass_eq_zero_iff A.hom
    (g ⁻¹ᵁ U₀ K) (g ⁻¹ᵁ U₁ K) (finite_preimage_standardCharts K g).2.2 c).mpr
      (A.originalOverlap_residue_zero_exists_difference ω hω g hg hsep c hα)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalDifferentialH1_eq_zero_of_trace_zero
