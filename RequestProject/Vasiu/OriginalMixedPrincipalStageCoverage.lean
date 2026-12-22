import RequestProject.Vasiu.OriginalMixedPrincipalCommonCertificates
import RequestProject.Vasiu.PrincipalMapCertificatesCover

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Distinguished piece images cover each actual stage chart precisely
because their SAME denominators generate the unit ideal and their images
are the corresponding principal opens. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] (U : ι → A.carrier.affineOpens)
  (σ : ∀ i, Finset Γ(A.carrier,(U i).1)) {R0 : Subalgebra ℤ R}

def MixedPrincipalStageCoverage
    (M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily U σ) R0)
    (K : Subalgebra R0 R) (G : A.FiniteAffineRestrictionMapData M K) : Prop :=
  ∀ i (x : PrimeSpectrum (M.stageRing K (Sum.inl i))), ∃ t : σ i,
    x ∈ Set.range (PrimeSpectrum.comap
      (G.stageRestriction (A.mixedPrincipalRestrictionIndex U σ ⟨i,t⟩)).toRingHom)

 theorem mixedPrincipalStageCoverage_of_certificates
    (M : A.FiniteAffineFamilyPolynomialModelData (A.mixedStandardPrincipalFamily U σ) R0)
    (K : Subalgebra R0 R) (G : A.FiniteAffineRestrictionMapData M K)
    (b : ∀ i, σ i → M.stageRing K (Sum.inl i))
    (hs : ∀ i, Ideal.span (Set.range (b i)) = ⊤)
    (hp : ∀ j : Σ i, σ i, PrincipalMapCertificate
      (G.stageRestriction (A.mixedPrincipalRestrictionIndex U σ j)).toRingHom (b j.1 j.2)) :
    A.MixedPrincipalStageCoverage U σ M K G := by
  intro i
  exact principalMapCertificates_cover
    (fun t : σ i => M.stageRing K (Sum.inr ⟨i,t⟩))
    (fun t => (G.stageRestriction (A.mixedPrincipalRestrictionIndex U σ ⟨i,t⟩)).toRingHom)
    (b i) (hs i) (fun t => hp ⟨i,t⟩)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.mixedPrincipalStageCoverage_of_certificates
