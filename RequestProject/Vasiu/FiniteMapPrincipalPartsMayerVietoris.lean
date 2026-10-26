import RequestProject.Vasiu.OriginalPrincipalPartsMayerVietoris
import RequestProject.Vasiu.ProjectiveLineTwoChartCover

/-! SAME finite-map cover: affine opens and cover identity are derived,
not assumptions. The witness retains the original connecting class. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]
  (R : Type u) [CommRing R]

theorem finiteMap_exists_principalPartsMVWitness
    (g : A.carrier ⟶ ProjectiveLine.P1Proj R) [IsFinite g]
    (n : ℕ) (z : Γ(A.identityPrincipalPartsModule n, ⊤)) :
    Nonempty (A.PrincipalPartsMVWitness n
      (g ⁻¹ᵁ ProjectiveLine.U₀ R) (g ⁻¹ᵁ ProjectiveLine.U₁ R)
      (ProjectiveLine.finite_preimage_standardCharts R g).2.2 z) := by
  obtain ⟨hU, hV, hcover⟩ := ProjectiveLine.finite_preimage_standardCharts R g
  exact A.exists_principalPartsMVWitness n _ _ hU hV hcover z

end VasiuICM.AbelianSchemeCore


#print axioms VasiuICM.AbelianSchemeCore.finiteMap_exists_principalPartsMVWitness
