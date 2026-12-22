import RequestProject.Vasiu.OriginalFiniteSeparatingParameter
import RequestProject.Vasiu.OriginalDifferentialSheafTraceOutput

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! One ORIGINAL parameter map for all orders, now with its actual global
original differential trace and every whole-chart canonical generic formula.
The original finite/separating/MV producer is invoked exactly once. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
  [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
local instance : IsIntegral (ProjectiveLine.P1Proj K) := ProjectiveLine.p1_isIntegral K

theorem exists_finite_separating_parameter_with_trace_and_MV :
    ∃ (g : A.carrier ⟶ ProjectiveLine.P1Proj K) (hf : IsFinite g) (hs : Surjective g),
      letI := hf
      letI := hs
      letI : Algebra (ProjectiveLine.P1Proj K).functionField A.carrier.functionField :=
        (dominantFunctionFieldMap g).hom.toAlgebra
      ∃ hbase : g ≫ ProjectiveLine.p1Struct K = A.hom,
      Module.Finite (ProjectiveLine.P1Proj K).functionField A.carrier.functionField ∧
      ∃ hsep : Algebra.IsSeparable (ProjectiveLine.P1Proj K).functionField A.carrier.functionField,
      ProjectiveLine.OriginalDifferentialSheafTraceOutput K A.hom g hbase hsep ∧
      ∀ (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n, ⊤)),
        Nonempty (A.PrincipalPartsMVWitness n
          (g ⁻¹ᵁ ProjectiveLine.U₀ K) (g ⁻¹ᵁ ProjectiveLine.U₁ K)
          (ProjectiveLine.finite_preimage_standardCharts K g).2.2 z) := by
  obtain ⟨g,hf,hs,hdata⟩ := A.exists_finite_separating_parameter_with_MV
  letI := hf
  letI := hs
  letI : Algebra (ProjectiveLine.P1Proj K).functionField A.carrier.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  obtain ⟨hbase,hfin,hsep,hMV⟩ := hdata
  refine ⟨g,hf,hs,hbase,hfin,hsep,?_,hMV⟩
  exact ProjectiveLine.originalDifferentialSheafTraceOutput_produced K A.hom g hbase hsep

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_finite_separating_parameter_with_trace_and_MV
