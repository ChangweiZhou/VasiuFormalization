import RequestProject.Vasiu.ParameterMapNumericalDifferentialTrace
import RequestProject.Vasiu.OriginalDifferentialPrincipalPartsMV
import RequestProject.Vasiu.OriginalFiniteSeparatingParameter

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Evaluation on the ORIGINAL differential obstruction, using the SAME
supplied global differential and SAME principal-parts MV witness. The final
A-only producer chooses its finite separating map once, before all orders and
all supplied differential frames. No local identity-residue or ML claim. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
local instance : IsIntegral (ProjectiveLine.P1Proj K) := ProjectiveLine.p1_isIntegral K

theorem parameterMapDifferentialExtTrace_principalPartsMV
    (g : A.carrier ⟶ ProjectiveLine.P1Proj K) [IsFinite g] [Surjective g]
    (hbase : g ≫ ProjectiveLine.p1Struct K = A.hom) :
    letI : Algebra (ProjectiveLine.P1Proj K).functionField A.carrier.functionField :=
      (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ (hsep : Algebra.IsSeparable (ProjectiveLine.P1Proj K).functionField A.carrier.functionField)
      (ω : Γ(A.hom.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
      (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n,⊤))
      (w : A.PrincipalPartsMVWitness n (g ⁻¹ᵁ ProjectiveLine.U₀ K) (g ⁻¹ᵁ ProjectiveLine.U₁ K)
        (ProjectiveLine.finite_preimage_standardCharts K g).2.2 z),
      ProjectiveLine.parameterMapDifferentialExtTrace K A.hom g hbase hsep
        (A.identityPrincipalPartsDifferentialLinearOfFrame ω hω n z) =
      ProjectiveLine.originalOverlapTraceResidue K A.hom g hbase
        (ProjectiveLine.parameterMapDifferentialSheafTrace K A.hom g hbase hsep)
        (Scheme.Modules.Hom.app (Scheme.Modules.unitHomOfTopSection ω)
          (ProjectiveLine.sourceChartOverlap K g) w.overlap) := by
  letI : Algebra (ProjectiveLine.P1Proj K).functionField A.carrier.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  intro hsep ω hω n z w
  rw [ProjectiveLine.parameterMapDifferentialExtTrace_apply,
    PrincipalPartsMVWitness.differential_connecting_class A ω hω n
      (g ⁻¹ᵁ ProjectiveLine.U₀ K) (g ⁻¹ᵁ ProjectiveLine.U₁ K)
      (ProjectiveLine.finite_preimage_standardCharts K g).2.2 z w,
    ProjectiveLine.parameterMapDifferentialH1Trace_apply_class]

theorem exists_parameterMapDifferentialTrace_principalPartsMV :
    ∃ (g : A.carrier ⟶ ProjectiveLine.P1Proj K) (hf : IsFinite g) (hs : Surjective g),
      letI := hf
      letI := hs
      letI : Algebra (ProjectiveLine.P1Proj K).functionField A.carrier.functionField :=
        (dominantFunctionFieldMap g).hom.toAlgebra
      ∃ hbase : g ≫ ProjectiveLine.p1Struct K = A.hom,
      Module.Finite (ProjectiveLine.P1Proj K).functionField A.carrier.functionField ∧
      ∃ hsep : Algebra.IsSeparable (ProjectiveLine.P1Proj K).functionField A.carrier.functionField,
      ∀ (ω : Γ(A.hom.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
        (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n,⊤)),
      ∃ w : A.PrincipalPartsMVWitness n (g ⁻¹ᵁ ProjectiveLine.U₀ K) (g ⁻¹ᵁ ProjectiveLine.U₁ K)
          (ProjectiveLine.finite_preimage_standardCharts K g).2.2 z,
        ProjectiveLine.parameterMapDifferentialExtTrace K A.hom g hbase hsep
          (A.identityPrincipalPartsDifferentialLinearOfFrame ω hω n z) =
        ProjectiveLine.originalOverlapTraceResidue K A.hom g hbase
          (ProjectiveLine.parameterMapDifferentialSheafTrace K A.hom g hbase hsep)
          (Scheme.Modules.Hom.app (Scheme.Modules.unitHomOfTopSection ω)
            (ProjectiveLine.sourceChartOverlap K g) w.overlap) := by
  obtain ⟨g,hf,hs,hdata⟩ := A.exists_finite_separating_parameter_with_MV
  letI := hf
  letI := hs
  letI : Algebra (ProjectiveLine.P1Proj K).functionField A.carrier.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  obtain ⟨hbase,hfin,hsep,hMV⟩ := hdata
  refine ⟨g,hf,hs,hbase,hfin,hsep,?_⟩
  intro ω hω n z
  obtain ⟨w⟩ := hMV n z
  exact ⟨w,A.parameterMapDifferentialExtTrace_principalPartsMV g hbase hsep ω hω n z w⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.parameterMapDifferentialExtTrace_principalPartsMV
#print axioms VasiuICM.AbelianSchemeCore.exists_parameterMapDifferentialTrace_principalPartsMV
