import RequestProject.Vasiu.OrderedLaurentShiftedKernelCochain
import RequestProject.Vasiu.ModuleCatConcreteHomologyFinite
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! The actual kernel complex vanishes above the finite coordinate-cover
bound, independently of any termination of the syzygy resolution. -/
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

theorem orderedLaurentShiftedKernelTerm_eq_zero {m : ℕ} (hm : N < m)
    (x : OrderedLaurentShiftedKernelTerm R N d e f hf n m) : x = 0 := by
  apply Subtype.ext
  funext S
  have hcard := Finset.card_le_univ S.val
  have hs := S.property
  change S.val.card = m at hs
  simp only [Fintype.card_fin] at hcard
  omega

theorem orderedLaurentShiftedKernelHomology_finite_above {q : ℕ} (hq : N ≤ q) :
    Module.Finite R
      ((orderedLaurentShiftedKernelCochainComplex R N d e f hf n).homology q) := by
  let K := orderedLaurentShiftedKernelCochainComplex R N d e f hf n
  letI : Subsingleton (K.sc q).X₂ := ⟨fun x y =>
    (orderedLaurentShiftedKernelTerm_eq_zero R N d e f hf n (by omega) x).trans
      (orderedLaurentShiftedKernelTerm_eq_zero R N d e f hf n (by omega) y).symm⟩
  letI : Module.Finite R (LinearMap.ker (K.sc q).g.hom) := inferInstance
  exact moduleCat_homology_finite_of_kernel (K.sc q)

end VasiuICM
#print axioms VasiuICM.orderedLaurentShiftedKernelTerm_eq_zero
#print axioms VasiuICM.orderedLaurentShiftedKernelHomology_finite_above
