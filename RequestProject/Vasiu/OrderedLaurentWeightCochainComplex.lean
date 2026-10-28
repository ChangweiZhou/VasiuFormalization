import RequestProject.Vasiu.OrderedLaurentMiddleExactness
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! The native cochain complex of the SAME ordered fixed-weight Laurent
terms: cohomological degree q is ordered tuple length q+1. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ) (n : ℤ)

def orderedLaurentWeightCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of
    (fun q => ModuleCat.of R (OrderedLaurentWeightTerm R N (q+1) n))
    (fun q => ModuleCat.ofHom (orderedLaurentWeightDifferential R N (q+1) n))
    (by
      intro q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact orderedLaurentWeightDifferential_sq R N (q+1) n s)

theorem orderedLaurentWeightCochainComplex_d (q : ℕ) :
    (orderedLaurentWeightCochainComplex R N n).d q (q+1) =
      ModuleCat.ofHom (orderedLaurentWeightDifferential R N (q+1) n) := by
  apply CochainComplex.of_d

theorem orderedLaurentWeightCochainComplex_term_eq_zero {q : ℕ} (hq : N ≤ q)
    (s : (orderedLaurentWeightCochainComplex R N n).X q) : s = 0 := by
  exact orderedLaurentWeightTerm_eq_zero_of_lt R (by omega) n s

end VasiuICM
#print axioms VasiuICM.orderedLaurentWeightCochainComplex
#print axioms VasiuICM.orderedLaurentWeightCochainComplex_d
#print axioms VasiuICM.orderedLaurentWeightCochainComplex_term_eq_zero
