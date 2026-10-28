import RequestProject.Vasiu.OrderedLaurentImageCochain
import RequestProject.Vasiu.OrderedLaurentKernelHomologyFinite

/-! Finiteness for the literal image complex of the same polynomial matrix,
from its actual kernel-to-free-to-image short exact sequence. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (d : ι → ℤ) (e : κ → ℤ)
variable (f : (ι → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
  (κ → MvPolynomial (Fin N) R))
variable (hf : ∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
  f x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) e n)
variable (n : ℤ)

def orderedLaurentImageShortComplex : ShortComplex (CochainComplex (ModuleCat R) ℕ) :=
  ShortComplex.mk (orderedLaurentShiftedKernelCochainInclusion R N d e f hf n)
    (orderedLaurentImageCochainProjection R N d e f hf n)
    (by
      apply HomologicalComplex.Hom.ext
      funext q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact x.property)

theorem orderedLaurentImageShortComplex_shortExact :
    (orderedLaurentImageShortComplex R N d e f hf n).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    intro x
    rw [Subtype.ext_iff]
    exact LinearMap.exact_subtype_ker_map
      (orderedLaurentShiftedMatrixTerm R N d e f hf n (q+1)) x
  · apply (ModuleCat.mono_iff_injective _).mpr
    exact Subtype.val_injective
  · apply (ModuleCat.epi_iff_surjective _).mpr
    exact (orderedLaurentShiftedMatrixTerm R N d e f hf n (q+1)).surjective_rangeRestrict

theorem orderedLaurentImageHomology_finite [IsNoetherianRing R]
    (hN : 0 < N) (q : ℕ) :
    Module.Finite R ((orderedLaurentImageCochainComplex R N d e f hf n).homology q) := by
  let S := orderedLaurentImageShortComplex R N d e f hf n
  letI : Module.Finite R (S.X₁.homology (q+1)) :=
    orderedLaurentKernelHomology_finite R N hN d e f hf n (q+1)
  letI : Module.Finite R (S.X₂.homology q) :=
    orderedLaurentShiftedCochain_homology_finite R N d n hN q
  exact cochainHomology_finite_dimensionShift S
    (orderedLaurentImageShortComplex_shortExact R N d e f hf n) q

end VasiuICM
#print axioms VasiuICM.orderedLaurentImageShortComplex_shortExact
#print axioms VasiuICM.orderedLaurentImageHomology_finite
