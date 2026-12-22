import RequestProject.Vasiu.PrincipalAugmentationTaylorJets

/-! # Naturality of actual repeated-division Taylor expansion

An augmentation-preserving B-algebra homomorphism transports the actual
parameter t to the actual parameter phi(t). Comparing the two canonical
division equations and cancelling the regular element phi(t) proves that
the literal divided remainders commute with phi. Induction then identifies
every coefficient, and power-series extensionality identifies the actual
Taylor homomorphisms.

All compatibility and regularity hypotheses are explicit theorem binders.
There is no injectivity, completeness, domain, field, or characteristic-zero
assumption. The final corollary identifies the accepted source finite-jet
trace with a coefficient of the actual target Taylor map; in a chart-to-stalk
application the target parameter is exactly the image of the retained chart
parameter.
-/

noncomputable section
open nonZeroDivisors

namespace VasiuICM

variable {B C D : Type*} [CommRing B] [CommRing C] [CommRing D]
  [Algebra B C] [Algebra B D]

/-- The actual divided remainder commutes with an augmentation-preserving
    algebra homomorphism when its actual parameter image is regular. -/
theorem principalAugmentationDividedRemainder_naturality
    (σ : C →ₐ[B] B) (τ : D →ₐ[B] B) (φ : C →ₐ[B] D)
    (hφ : ∀ x : C, τ (φ x) = σ x) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hφt : φ t ∈ nonZeroDivisors D)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
    (hJ : RingHom.ker τ.toRingHom = Ideal.span {φ t}) (x : C) :
    φ (principalAugmentationDividedRemainder σ ht hI x) =
      principalAugmentationDividedRemainder τ hφt hJ (φ x) := by
  apply regularParameter_mul_left_cancel hφt
  apply add_left_cancel (a := algebraMap B D (σ x))
  calc
    algebraMap B D (σ x) +
        φ t * φ (principalAugmentationDividedRemainder σ ht hI x) =
        φ (algebraMap B C (σ x) +
          t * principalAugmentationDividedRemainder σ ht hI x) := by
      simp only [map_add, map_mul, φ.commutes]
    _ = φ x := congrArg φ (principalAugmentationDividedRemainder_spec σ ht hI x)
    _ = algebraMap B D (σ x) +
        φ t * principalAugmentationDividedRemainder τ hφt hJ (φ x) := by
      simpa only [hφ x] using!
        (principalAugmentationDividedRemainder_spec τ hφt hJ (φ x)).symm

/-- Every coefficient from actual repeated division is preserved. -/
theorem principalAugmentationTaylorCoefficient_naturality
    (σ : C →ₐ[B] B) (τ : D →ₐ[B] B) (φ : C →ₐ[B] D)
    (hφ : ∀ x : C, τ (φ x) = σ x) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hφt : φ t ∈ nonZeroDivisors D)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
    (hJ : RingHom.ker τ.toRingHom = Ideal.span {φ t}) (n : ℕ) (x : C) :
    principalAugmentationTaylorCoefficient τ hφt hJ n (φ x) =
      principalAugmentationTaylorCoefficient σ ht hI n x := by
  induction n generalizing x with
  | zero => exact hφ x
  | succ n ih =>
      change
        principalAugmentationTaylorCoefficient τ hφt hJ n
            (principalAugmentationDividedRemainder τ hφt hJ (φ x)) =
          principalAugmentationTaylorCoefficient σ ht hI n
            (principalAugmentationDividedRemainder σ ht hI x)
      rw [← principalAugmentationDividedRemainder_naturality
        σ τ φ hφ ht hφt hI hJ x]
      exact ih (principalAugmentationDividedRemainder σ ht hI x)

/-- Literal equality of the target and source Taylor expansions of the
    same original element, using the actual image of the original parameter. -/
theorem principalAugmentationTaylor_naturality
    (σ : C →ₐ[B] B) (τ : D →ₐ[B] B) (φ : C →ₐ[B] D)
    (hφ : ∀ x : C, τ (φ x) = σ x) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hφt : φ t ∈ nonZeroDivisors D)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
    (hJ : RingHom.ker τ.toRingHom = Ideal.span {φ t}) (x : C) :
    principalAugmentationTaylor τ hφt hJ (φ x) =
      principalAugmentationTaylor σ ht hI x := by
  ext n
  rw [principalAugmentationTaylor_coeff, principalAugmentationTaylor_coeff]
  exact principalAugmentationTaylorCoefficient_naturality
    σ τ φ hφ ht hφt hI hJ n x

/-- The same compatibility as an equality of B-algebra homomorphisms. -/
theorem principalAugmentationTaylor_comp
    (σ : C →ₐ[B] B) (τ : D →ₐ[B] B) (φ : C →ₐ[B] D)
    (hφ : ∀ x : C, τ (φ x) = σ x) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hφt : φ t ∈ nonZeroDivisors D)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
    (hJ : RingHom.ker τ.toRingHom = Ideal.span {φ t}) :
    (principalAugmentationTaylor τ hφt hJ).comp φ =
      principalAugmentationTaylor σ ht hI := by
  apply AlgHom.ext
  intro x
  exact principalAugmentationTaylor_naturality σ τ φ hφ ht hφt hI hJ x

/-- The accepted original finite-jet trace is a coefficient of the actual
    target Taylor series, with the same retained parameter transported by φ. -/
theorem principalAugmentationJetTopCoefficient_eq_mapped_taylor_coeff
    (σ : C →ₐ[B] B) (τ : D →ₐ[B] B) (φ : C →ₐ[B] D)
    (hφ : ∀ x : C, τ (φ x) = σ x) {t : C}
    (ht : t ∈ nonZeroDivisors C)
    (hφt : φ t ∈ nonZeroDivisors D)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t})
    (hJ : RingHom.ker τ.toRingHom = Ideal.span {φ t}) (n : ℕ) (x : C) :
    principalAugmentationJetTopCoefficient σ ht hI n
        (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) x) =
      PowerSeries.coeff n (principalAugmentationTaylor τ hφt hJ (φ x)) := by
  rw [principalAugmentationJetTopCoefficient_eq_taylor_coeff,
    principalAugmentationTaylor_naturality σ τ φ hφ ht hφt hI hJ x]

end VasiuICM

-- Focused axiom reports.
#print axioms VasiuICM.principalAugmentationDividedRemainder_naturality
#print axioms VasiuICM.principalAugmentationTaylor_naturality
