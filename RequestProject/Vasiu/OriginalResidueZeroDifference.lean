import RequestProject.Vasiu.OriginalDifferentialFunctionalScalar
import RequestProject.Vasiu.OriginalSectionsRestrictionLinear
import RequestProject.Vasiu.ResidueKernelDifferenceLift

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual residue-zero overlap sections are literal first-minus-second
restrictions. The all-functional representation is derived, not assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine

theorem originalResidue_zero_exists_difference
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
    (ω : Γ(A.hom.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = A.hom) :
    letI := A.carrier_isIntegral_of_field_of_relativeDimensionOne
    letI := p1_isIntegral K
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField A.carrier.functionField,
    ∀ c : Γ(A.hom.kaehler,g ⁻¹ᵁ targetOverlap K),
    originalPreimageOverlapTraceResidue K A.hom g hg
      (parameterMapDifferentialSheafTrace K A.hom g hg hsep) c = 0 →
    ∃ a : Γ(A.hom.kaehler,g ⁻¹ᵁ U₀ K), ∃ b : Γ(A.hom.kaehler,g ⁻¹ᵁ U₁ K),
      A.hom.kaehler.presheaf.map (homOfLE (g.preimage_mono
        (show targetOverlap K ≤ U₀ K from inf_le_left))).op a -
      A.hom.kaehler.presheaf.map (homOfLE (g.preimage_mono
        (show targetOverlap K ≤ U₁ K from inf_le_right))).op b = c := by
  letI := A.carrier_isIntegral_of_field_of_relativeDimensionOne
  letI := p1_isIntegral K
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  dsimp only
  intro hsep c hc
  let U := g ⁻¹ᵁ U₀ K
  let V := g ⁻¹ᵁ U₁ K
  let W := g ⁻¹ᵁ targetOverlap K
  letI := A.hom.sectionsAlgebra U
  letI := A.hom.sectionsAlgebra V
  letI := A.hom.sectionsAlgebra W
  letI : Module K Γ(A.hom.kaehler,U) := Module.compHom _ (algebraMap K Γ(A.carrier,U))
  letI : Module K Γ(A.hom.kaehler,V) := Module.compHom _ (algebraMap K Γ(A.carrier,V))
  letI : Module K Γ(A.hom.kaehler,W) := Module.compHom _ (algebraMap K Γ(A.carrier,W))
  let f := originalSectionsRestrictionLinear A.hom A.hom.kaehler
    (g.preimage_mono (show targetOverlap K ≤ U₀ K from inf_le_left))
  let r := originalSectionsRestrictionLinear A.hom A.hom.kaehler
    (g.preimage_mono (show targetOverlap K ≤ U₁ K from inf_le_right))
  let R := originalPreimageOverlapTraceResidue K A.hom g hg
    (parameterMapDifferentialSheafTrace K A.hom g hg hsep)
  exact exists_difference_of_residue_zero f r R
    (fun L h0 h1 => A.originalDifferentialFunctional_is_trace_multiple ω hω g hg
      hsep L h0 h1) c hc

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalResidue_zero_exists_difference
