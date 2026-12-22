import RequestProject.Vasiu.OriginalResidueZeroDifference
import RequestProject.Vasiu.OriginalDifferentialMayerVietorisExact

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Numerical detection on the original overlap, using actual scalar duality.
No injectivity of the module-Ext forgetful map is asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine

theorem originalOverlap_residue_zero_exists_difference
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
    (ω : Γ(A.hom.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = A.hom) :
    letI := A.carrier_isIntegral_of_field_of_relativeDimensionOne
    letI := p1_isIntegral K
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField A.carrier.functionField,
    ∀ c : Γ(A.hom.kaehler,sourceChartOverlap K g),
    originalOverlapTraceResidue K A.hom g hg
      (parameterMapDifferentialSheafTrace K A.hom g hg hsep) c = 0 →
    ∃ a : Γ(A.hom.kaehler,g ⁻¹ᵁ U₀ K), ∃ b : Γ(A.hom.kaehler,g ⁻¹ᵁ U₁ K),
      A.hom.kaehler.presheaf.map (homOfLE inf_le_left).op a -
      A.hom.kaehler.presheaf.map (homOfLE inf_le_right).op b = c := by
  letI := A.carrier_isIntegral_of_field_of_relativeDimensionOne
  letI := p1_isIntegral K
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  dsimp only
  intro hsep c hc
  let W := sourceChartOverlap K g
  let W' := g ⁻¹ᵁ targetOverlap K
  letI := A.hom.sectionsAlgebra W
  letI := A.hom.sectionsAlgebra W'
  letI : Module K Γ(A.hom.kaehler,W) := Module.compHom _ (algebraMap K Γ(A.carrier,W))
  letI : Module K Γ(A.hom.kaehler,W') := Module.compHom _ (algebraMap K Γ(A.carrier,W'))
  let E := originalSectionsEqLinearEquiv A.hom A.hom.kaehler W W'
    (g.preimage_inf (U := U₀ K) (V := U₁ K)).symm
  obtain ⟨a,b,hab⟩ := A.originalResidue_zero_exists_difference ω hω g hg hsep (E c) hc
  refine ⟨a,b,?_⟩
  apply E.injective
  rw [map_sub]
  have h0 : ∀ z : Γ(A.hom.kaehler,g ⁻¹ᵁ U₀ K),
      E (A.hom.kaehler.presheaf.map (homOfLE inf_le_left).op z) =
        A.hom.kaehler.presheaf.map (homOfLE (g.preimage_mono
          (show targetOverlap K ≤ U₀ K from inf_le_left))).op z := by
    intro z
    rw [originalSectionsEqLinearEquiv_apply, ← ConcreteCategory.comp_apply,
      ← CategoryTheory.Functor.map_comp]
    rfl
  have h1 : ∀ z : Γ(A.hom.kaehler,g ⁻¹ᵁ U₁ K),
      E (A.hom.kaehler.presheaf.map (homOfLE inf_le_right).op z) =
        A.hom.kaehler.presheaf.map (homOfLE (g.preimage_mono
          (show targetOverlap K ≤ U₁ K from inf_le_right))).op z := by
    intro z
    rw [originalSectionsEqLinearEquiv_apply, ← ConcreteCategory.comp_apply,
      ← CategoryTheory.Functor.map_comp]
    rfl
  rw [h0,h1]
  exact hab

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalOverlap_residue_zero_exists_difference
