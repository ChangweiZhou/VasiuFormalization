import RequestProject.Vasiu.OrderedLaurentShiftedKernelSurjection
import RequestProject.Vasiu.CochainHomologyFiniteDimensionShift
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! The native short-exact row of the SAME localized polynomial matrices.
Its exactness is proved from the actual ordered degreewise maps. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ)
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable (d : ι → ℤ) (e : κ → ℤ) (a : τ → ℤ)
variable (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
  (κ → MvPolynomial (Fin N) R))
variable (g : (κ → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
  (τ → MvPolynomial (Fin N) R))
variable (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
  f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
variable (hg : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n →
  g x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) a n)
variable (hex : Function.Exact f g) (n : ℤ)

def orderedLaurentKernelShortComplex : ShortComplex (CochainComplex (ModuleCat R) ℕ) :=
  ShortComplex.mk (orderedLaurentShiftedKernelCochainInclusion R N d e f hf n)
    (orderedLaurentShiftedKernelCochainSurjection R N d e a f g hf hg hex n)
    (by
      apply HomologicalComplex.Hom.ext
      funext q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (orderedLaurentShiftedKernelSurjectionTerm_exact
        R N d e a f g hf hg hex n (q+1)).apply_apply_eq_zero x)

theorem orderedLaurentKernelShortComplex_shortExact :
    (orderedLaurentKernelShortComplex R N d e a f g hf hg hex n).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    exact orderedLaurentShiftedKernelSurjectionTerm_exact R N d e a f g hf hg hex n (q+1)
  · apply (ModuleCat.mono_iff_injective _).mpr
    exact Subtype.val_injective
  · apply (ModuleCat.epi_iff_surjective _).mpr
    exact orderedLaurentShiftedKernelSurjectionTerm_surjective R N d e a f g hf hg hex n (q+1)

end VasiuICM
#print axioms VasiuICM.orderedLaurentKernelShortComplex
#print axioms VasiuICM.orderedLaurentKernelShortComplex_shortExact
