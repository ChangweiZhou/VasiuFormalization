import RequestProject.Vasiu.PartialLaurentHomogeneousAwayEquiv
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Actual sections on a nonempty standard projective coordinate overlap,
identified with the weight-zero partial Laurent ring via the native
Proj.basicOpenIsoAway. No section-ring comparison is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]

def polynomialProjectiveOverlapLaurentEquiv (hJ : J.Nonempty) :
    Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin N) R),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R)
        (partialLaurentDenominator N J R)) ≃+* partialLaurentWeightComponent N J R 0 :=
  ((Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule (Fin N) R)
    (partialLaurentDenominator N J R) (partialLaurentDenominator_homogeneous N J R)
    (Finset.card_pos.mpr hJ)).commRingCatIsoToRingEquiv).symm.trans
      (partialLaurentHomogeneousAwayEquiv N J R)

theorem polynomialProjectiveOverlapLaurentEquiv_awayToSection (hJ : J.Nonempty)
    (u : PartialLaurentHomogeneousAway N J R) :
    polynomialProjectiveOverlapLaurentEquiv N J R hJ
      ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin N) R)
        (partialLaurentDenominator N J R)) u) = partialLaurentHomogeneousAwayEquiv N J R u := by
  let e := (Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule (Fin N) R)
    (partialLaurentDenominator N J R) (partialLaurentDenominator_homogeneous N J R)
    (Finset.card_pos.mpr hJ)).commRingCatIsoToRingEquiv
  change partialLaurentHomogeneousAwayEquiv N J R (e.symm (e u)) = _
  rw [e.symm_apply_apply]

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveOverlapLaurentEquiv
