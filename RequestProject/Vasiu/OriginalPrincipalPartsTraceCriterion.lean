import RequestProject.Vasiu.OriginalDifferentialH1TraceDetection
import RequestProject.Vasiu.IdentityDifferentialImageZeroLift

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original principal parts lift exactly when their SAMEω numerical
trace obstruction vanishes. No whole Ext comparison injectivity is used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine

theorem identityPrincipalParts_lift_iff_trace_zero
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
    (ω : Γ(A.hom.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = A.hom) :
    letI := A.carrier_isIntegral_of_field_of_relativeDimensionOne
    letI := p1_isIntegral K
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField A.carrier.functionField,
    ∀ (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n,⊤)),
      (∃ w : Γ(A.identityDivisorModule n,⊤),
        Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) ⊤ w = z) ↔
      parameterMapDifferentialExtTrace K A.hom g hg hsep
        (A.identityPrincipalPartsDifferentialLinearOfFrame ω hω n z) = 0 := by
  letI := A.carrier_isIntegral_of_field_of_relativeDimensionOne
  letI := p1_isIntegral K
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  intro hsep n z
  constructor
  · intro hz
    have hδ := (A.identityPrincipalPartsDifferentialObstructionOfFrame_eq_zero_iff
      ω hω n z).mpr hz
    have hδ' : A.identityPrincipalPartsDifferentialLinearOfFrame ω hω n z = 0 := hδ
    rw [hδ',map_zero]
  · intro hz
    rw [parameterMapDifferentialExtTrace_apply] at hz
    exact A.identityPrincipalParts_lift_of_differentialAbelianImage_eq_zero ω hω n z
      (A.originalDifferentialH1_eq_zero_of_trace_zero ω hω g hg hsep _ hz)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_lift_iff_trace_zero
