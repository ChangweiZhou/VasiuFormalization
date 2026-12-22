import RequestProject.Vasiu.IdentityStalkRegularParameter
import RequestProject.Vasiu.AbelianIdentityFiniteParameter
import RequestProject.Vasiu.FiniteMapPrincipalPartsMayerVietoris

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original-data existence: one actual finite surjective map is chosen
before all orders and principal parts. All native MV witnesses are produced.
This asserts no separability, numerical trace or residue comparison. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem exists_finiteMap_principalPartsMVWitness
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom] :
    ∃ (g : A.carrier ⟶ ProjectiveLine.P1Proj K) (hf : IsFinite g),
      letI := hf
      Surjective g ∧ g ≫ ProjectiveLine.p1Struct K = A.hom ∧
      ∀ (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n, ⊤)),
        Nonempty (A.PrincipalPartsMVWitness n
          (g ⁻¹ᵁ ProjectiveLine.U₀ K) (g ⁻¹ᵁ ProjectiveLine.U₁ K)
          (ProjectiveLine.finite_preimage_standardCharts K g).2.2 z) := by
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨t, ht, hnu⟩ := A.exists_identity_stalk_nonzero_nonunit s
  obtain ⟨g, hf, hs, hb, hg, hx, ho⟩ :=
    A.exists_finite_surjective_identity_parameter s t ht hnu
  letI := hf
  exact ⟨g, hf, hs, hb, fun n z => A.finiteMap_exists_principalPartsMVWitness K g n z⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_finiteMap_principalPartsMVWitness
