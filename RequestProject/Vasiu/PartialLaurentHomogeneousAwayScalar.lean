import RequestProject.Vasiu.PartialLaurentHomogeneousAwayEquiv

/-! Structural R-linearity of the actual homogeneous-localization/weight-zero
comparison. The source scalar map is exactly graded constants then native
fromZeroRingHom, as in the projective structural morphism. -/
noncomputable section
universe u
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]

def partialLaurentHomogeneousAwayConstants : R →+* PartialLaurentHomogeneousAway N J R :=
  (HomogeneousLocalization.fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin N) R)
    (Submonoid.powers (partialLaurentDenominator N J R))).comp
      (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin N) R 0))

theorem partialLaurentHomogeneousAwayMap_constants (r : R) :
    partialLaurentHomogeneousAwayMap N J R (partialLaurentHomogeneousAwayConstants N J R r) =
      algebraMap R (PartialLaurentRing N J R) r := by
  have hp : MvPolynomial.C r ∈ MvPolynomial.homogeneousSubmodule (Fin N) R (0 • J.card) := by
    simpa using! MvPolynomial.isHomogeneous_C (Fin N) r
  have h := partialLaurentHomogeneousAwayMap_mk_spec N J R 0 (MvPolynomial.C r) hp
  change partialLaurentHomogeneousAwayMap N J R
    (HomogeneousLocalization.Away.mk _ (partialLaurentDenominator_homogeneous N J R)
      0 (MvPolynomial.C r) hp) = _
  simpa only [pow_zero,mul_one,partialLaurentPolynomialMap_C] using! h

def partialLaurentHomogeneousAwayAlgEquiv :
    letI := (partialLaurentHomogeneousAwayConstants N J R).toAlgebra
    -- Mathlib Dec 2026: name the algebra actions, which `≃ₐ[R]` no longer picks by itself.
    @AlgEquiv R (PartialLaurentHomogeneousAway N J R) (partialLaurentWeightComponent N J R 0)
      _ _ _ _ Algebra.toSMul Algebra.toSMul := by
  letI := (partialLaurentHomogeneousAwayConstants N J R).toAlgebra
  exact (AlgEquiv.ofCommutes (partialLaurentHomogeneousAwayEquiv N J R) (fun r => Subtype.ext (partialLaurentHomogeneousAwayMap_constants N J R r)))

end VasiuICM
#print axioms VasiuICM.partialLaurentHomogeneousAwayMap_constants
#print axioms VasiuICM.partialLaurentHomogeneousAwayAlgEquiv
