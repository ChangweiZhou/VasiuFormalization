import RequestProject.Vasiu.FiniteMatrixCoefficientLocalization
import RequestProject.Vasiu.PartialLaurentLocalization
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Native exact localization of the SAME actual finite polynomial matrices. -/
noncomputable section
universe u v w z
namespace VasiuICM
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]
variable {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]
variable {ι₂ : Type z} [Fintype ι₂]

theorem partialLaurentFiniteMatrix_exact
    (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (κ → MvPolynomial (Fin N) R))
    (g : (κ → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (ι₂ → MvPolynomial (Fin N) R)) (hex : Function.Exact f g) :
    Function.Exact
      (finiteMatrixCoefficientMap (MvPolynomial (Fin N) R) (PartialLaurentRing N J R) f)
      (finiteMatrixCoefficientMap (MvPolynomial (Fin N) R) (PartialLaurentRing N J R) g) := by
  let U := Submonoid.powers (partialLaurentDenominator N J R)
  have h := IsLocalizedModule.map_exact U
    (finiteFreeCoefficientMap (MvPolynomial (Fin N) R) (PartialLaurentRing N J R) ι)
    (finiteFreeCoefficientMap (MvPolynomial (Fin N) R) (PartialLaurentRing N J R) κ)
    (finiteFreeCoefficientMap (MvPolynomial (Fin N) R) (PartialLaurentRing N J R) ι₂) f g hex
  rw [← finiteMatrixCoefficientMap_eq_localizedMap
    (MvPolynomial (Fin N) R) (PartialLaurentRing N J R) U f,
    ← finiteMatrixCoefficientMap_eq_localizedMap
    (MvPolynomial (Fin N) R) (PartialLaurentRing N J R) U g] at h
  exact h

end VasiuICM
#print axioms VasiuICM.partialLaurentFiniteMatrix_exact
