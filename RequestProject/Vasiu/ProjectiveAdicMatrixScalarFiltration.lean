import RequestProject.Vasiu.ProjectiveAdicMatrixLocalization
import Mathlib.RingTheory.Ideal.Maps

/-! The uniform localized matrix filtration has the ORIGINAL R-ideal action,
not an unnamed polynomial coefficient action. Still no fixed-weight or
completion comparison is asserted. -/
noncomputable section
universe u v w
namespace VasiuICM
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]

theorem partialLaurentFiniteMatrix_uniform_artinRees_originalScalars
    (I : Ideal R)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R)) :
    ∃ c : ℕ, ∀ (J : Finset (Fin N)) (n : ℕ), c ≤ n →
      let F := (finiteMatrixCoefficientMap (MvPolynomial (Fin N) R)
        (PartialLaurentRing N J R) f).restrictScalars R
      I ^ n • ⊤ ⊓ LinearMap.range F =
        I ^ (n-c) • (I ^ c • ⊤ ⊓ LinearMap.range F) := by
  obtain ⟨c,hc⟩ := partialLaurentFiniteMatrix_uniform_artinRees N R I f
  refine ⟨c,?_⟩
  intro J n hn
  have h := congrArg (Submodule.restrictScalars R) (hc J n hn)
  dsimp only at h ⊢
  simp only [← Ideal.map_pow,Submodule.restrictScalars_inf,
    Ideal.smul_restrictScalars,Submodule.restrictScalars_top,
    LinearMap.range_restrictScalars] at h ⊢
  exact h

end VasiuICM
#print axioms VasiuICM.partialLaurentFiniteMatrix_uniform_artinRees_originalScalars
