import RequestProject.Vasiu.ModuleIsoCochainTransfer
import RequestProject.Vasiu.OriginalOverlapResidueDetection
import RequestProject.Vasiu.OriginalParameterDifferentialTraceMV
import RequestProject.Vasiu.FiniteMapPrincipalPartsMayerVietoris
import RequestProject.Vasiu.IdentityDivisorOffIdentityFrame

/-! Every original positive-divisor overlap cochain is a coboundary once
actual numerical boundary surjectivity is supplied. The final field receiver
derives that surjectivity and off-identity geometry from the SAME produced map.
The proof matches a residue by an actual PP witness, subtracts it, and uses
checked differential residue detection; no PP acyclicity or Ext injection. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
local instance : IsIntegral (P1Proj K) := p1_isIntegral K

theorem identityDivisor_overlap_difference_of_numerical_surjective
    (ω : Γ(A.hom.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hbase : g ≫ p1Struct K = A.hom) :
    letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
      (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ (hsep : Algebra.IsSeparable (P1Proj K).functionField A.carrier.functionField)
      (n : ℕ),
    (∀ p ∈ sourceChartOverlap K g, p ∉ Set.range A.one.base) →
    Function.Surjective (fun z : Γ(A.identityPrincipalPartsModule (n+1),⊤) =>
      parameterMapDifferentialExtTrace K A.hom g hbase hsep
        (A.identityPrincipalPartsDifferentialLinearOfFrame ω hω (n+1) z)) →
    ∀ c : Γ(A.identityDivisorModule (n+1),sourceChartOverlap K g),
      ∃ a : Γ(A.identityDivisorModule (n+1),g ⁻¹ᵁ U₀ K),
      ∃ b : Γ(A.identityDivisorModule (n+1),g ⁻¹ᵁ U₁ K),
        (A.identityDivisorModule (n+1)).presheaf.map (homOfLE inf_le_left).op a -
          (A.identityDivisorModule (n+1)).presheaf.map (homOfLE inf_le_right).op b = c := by
  letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  intro hsep n hOff hSurj c
  let U := g ⁻¹ᵁ U₀ K
  let V := g ⁻¹ᵁ U₁ K
  let W := sourceChartOverlap K g
  let E := Scheme.Modules.unitIsoOfGlobalFrame ω hω
  let J := A.unitToIdentityDivisor (n+1)
  obtain ⟨u,hu⟩ := A.identityPrincipalPartsProjection_section_kernel (n+1) W c
    (A.identityPrincipalParts_section_eq_zero_of_disjoint_image W hOff (n+1) _)
  let α := Scheme.Modules.Hom.app E.hom W u
  let R := originalOverlapTraceResidue K A.hom g hbase
    (parameterMapDifferentialSheafTrace K A.hom g hbase hsep)
  obtain ⟨z,hz⟩ := hSurj (R α)
  obtain ⟨w⟩ := A.finiteMap_exists_principalPartsMVWitness K g (n+1) z
  have hR : R (Scheme.Modules.Hom.app E.hom W w.overlap) = R α :=
    (A.parameterMapDifferentialExtTrace_principalPartsMV g hbase hsep
      ω hω (n+1) z w).symm.trans hz
  have hzero : R (α - Scheme.Modules.Hom.app E.hom W w.overlap) = 0 := by
    rw [map_sub, hR, sub_self]
  obtain ⟨a,b,hab⟩ := A.originalOverlap_residue_zero_exists_difference
    ω hω g hbase hsep (α - Scheme.Modules.Hom.app E.hom W w.overlap) hzero
  apply moduleIso_add_lift_difference E J U V c u w.overlap w.left w.right hu w.difference a b
  rw [map_sub]
  exact hab

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_overlap_difference_of_numerical_surjective
