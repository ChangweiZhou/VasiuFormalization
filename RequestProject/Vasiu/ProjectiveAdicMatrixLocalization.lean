import RequestProject.Vasiu.PartialLaurentFiniteMatrixExact
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Polynomial.Basic

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-! A uniform polynomial Artin--Rees exponent survives on the SAME actual
partial-Laurent matrix on every chart. The ambient Laurent modules are NOT
asserted finite over R. This is not yet fixed-weight pro-exactness or formal
functions: the coefficient-ideal/fixed-weight filtration comparison remains. -/
noncomputable section
universe u v w
namespace VasiuICM
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]

/-- One exponent from the original finite polynomial module works on every
actual coordinate localization, retaining literal polynomial scalar actions. -/
theorem partialLaurentFiniteMatrix_uniform_artinRees
    (I : Ideal R)
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R)) :
    ∃ c : ℕ, ∀ (J : Finset (Fin N)) (n : ℕ), c ≤ n →
      let K := I.map (algebraMap R (MvPolynomial (Fin N) R))
      let F := (finiteMatrixCoefficientMap (MvPolynomial (Fin N) R)
        (PartialLaurentRing N J R) f).restrictScalars (MvPolynomial (Fin N) R)
      K ^ n • ⊤ ⊓ LinearMap.range F =
        K ^ (n-c) • (K ^ c • ⊤ ⊓ LinearMap.range F) := by
  let P := MvPolynomial (Fin N) R
  let K : Ideal P := I.map (algebraMap R P)
  obtain ⟨c,hc⟩ := K.exists_pow_inf_eq_pow_smul (LinearMap.range f)
  refine ⟨c,?_⟩
  intro J n hn
  let U := Submonoid.powers (partialLaurentDenominator N J R)
  let l := finiteFreeCoefficientMap P (PartialLaurentRing N J R) κ
  have h := congrArg (Submodule.localized₀ U l) (hc n hn)
  simp only [Submodule.localized₀_inf,Submodule.localized₀_smul,
    Submodule.localized₀_top] at h
  have hr : (LinearMap.range f).localized₀ U l =
      LinearMap.range ((finiteMatrixCoefficientMap P (PartialLaurentRing N J R) f).restrictScalars P) := by
    rw [finiteMatrixCoefficientMap_eq_localizedMap P (PartialLaurentRing N J R) U]
    exact (LinearMap.range_localizedMap_eq_localized₀_range U
      (finiteFreeCoefficientMap P (PartialLaurentRing N J R) ι) l f).symm
  rw [hr] at h
  exact h

end VasiuICM
#print axioms VasiuICM.partialLaurentFiniteMatrix_uniform_artinRees
