import RequestProject.Vasiu.DominantFunctionFieldFinite
import RequestProject.Vasiu.AbelianIdentityParameterSeparable
import RequestProject.Vasiu.IdentityStalkRegularParameter
import RequestProject.Vasiu.AbelianIdentityFiniteParameter
import RequestProject.Vasiu.FiniteMapPrincipalPartsMayerVietoris

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! One actual finite separating parameter map, constructed from the ORIGINAL
identity Cartier chart before all orders. No supplied map, uniformizer,
separability, cover, lift or cohomology-vanishing premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
  [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
local instance : IsIntegral (ProjectiveLine.P1Proj K) := ProjectiveLine.p1_isIntegral K

theorem exists_finite_separating_parameter_with_MV :
    ∃ (g : A.carrier ⟶ ProjectiveLine.P1Proj K) (hf : IsFinite g) (hs : Surjective g),
      letI := hf
      letI := hs
      letI : Algebra (ProjectiveLine.P1Proj K).functionField A.carrier.functionField :=
        (dominantFunctionFieldMap g).hom.toAlgebra
      g ≫ ProjectiveLine.p1Struct K = A.hom ∧
      Module.Finite (ProjectiveLine.P1Proj K).functionField A.carrier.functionField ∧
      Algebra.IsSeparable (ProjectiveLine.P1Proj K).functionField A.carrier.functionField ∧
      ∀ (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n, ⊤)),
        Nonempty (A.PrincipalPartsMVWitness n
          (g ⁻¹ᵁ ProjectiveLine.U₀ K) (g ⁻¹ᵁ ProjectiveLine.U₁ K)
          (ProjectiveLine.finite_preimage_standardCharts K g).2.2 z) := by
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨V, U, hsV, hUV, hpre, b, hb, hI⟩ := A.exists_identity_cartier_affineChart s
  obtain ⟨hx, htreg, htmax⟩ := A.identity_stalk_regular_parameter_of_chart s V U hsV hpre b hb hI
  let t := A.carrier.presheaf.germ U.1 (A.one s) hx b
  have ht : t ≠ 0 := nonZeroDivisors.ne_zero htreg
  have hnu : ¬ IsUnit t := by
    apply (IsLocalRing.mem_maximalIdeal _).mp
    rw [htmax]
    exact Ideal.subset_span (Set.mem_singleton t)
  obtain ⟨g, hf, hs, hbase, hg, halign, horigin⟩ :=
    A.exists_finite_surjective_identity_parameter s t ht hnu
  letI := hf
  letI := hs
  refine ⟨g, hf, hs, hbase, finite_dominantFunctionFieldMap_finite g, ?_, fun n z => A.finiteMap_exists_principalPartsMVWitness K g n z⟩
  exact A.identity_parameter_generic_isSeparable s t htmax g hbase halign

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_finite_separating_parameter_with_MV
