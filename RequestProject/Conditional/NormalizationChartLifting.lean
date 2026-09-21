import RequestProject.Foundations.IntegralFactorization
import RequestProject.Concrete.AffineNormalization

/-!
# Chartwise lifting through the normalization

`IntegralFactorization.existsUnique_relLift` is stated for an arbitrary integral
algebra.  On an affine chart of the normalization situation of [Va3, 3.4.1] the
integral algebra is the actual normalization ring
`AffineNormalization.ringNormalizationIn A L = integralClosure A L`, which the
project already uses as the affine model of `Scheme.normalization`
(`SchemeNormalization.affineNormalizationIso`).

This module records that specialization.  It is the **algebraic content** of the
lifting clause `NormalizationLiftsHealthyRegular`: on a chart where the test
scheme is `Spec R` with `R` a normal domain, a morphism to the base together
with a generic lift into `Frac(R)` lifts through the normalization, uniquely.

What is *not* done here: the passage from these chartwise lifts to a morphism of
schemes.  That requires covering the test scheme by affine charts and gluing,
using the uniqueness clause below on overlaps, together with the identification
`SchemeNormalization.affineNormalizationIso`.  Until that is done,
`NormalizationLiftsHealthyRegular` remains an input of
`NormalizationFirstEP.hasExtensionProperty_normalization`; this module does not
discharge it.

## Contents (no `sorry`, no new axioms)

* `existsUnique_normalizationLift` — the chartwise lifting statement for the
  actual normalization ring.
* `normalizationLift` and `normalizationLift_unique` — its constructive and
  uniqueness halves, the latter being what makes chartwise lifts glue.
-/

noncomputable section

namespace VasiuICM
namespace NormalizationChartLifting

open AffineNormalization

universe u v

variable {A : Type u} [CommRing A]
variable {L : Type v} [CommRing L] [Algebra A L]
variable {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra A R]
variable {F : Type u} [CommRing F] [Algebra R F] [IsFractionRing R F]
variable [Algebra A F] [IsScalarTower A R F]

/-- **The chartwise lift through the normalization.**

`R` is the coordinate ring of a normal affine test scheme, `F` its fraction
field, and `φ` the generic lift.  The normalization ring `integralClosure A L`
is integral over `A`, so every value of `φ` is integral over `A`, hence over
`R`, hence lies in `R` because `R` is normal. -/
def normalizationLift (φ : ringNormalizationIn A L →ₐ[A] F) :
    ringNormalizationIn A L →ₐ[A] R :=
  IntegralFactorization.relLift (R := R) φ

@[simp]
theorem algebraMap_normalizationLift (φ : ringNormalizationIn A L →ₐ[A] F)
    (b : ringNormalizationIn A L) :
    algebraMap R F (normalizationLift (R := R) φ b) = φ b :=
  IntegralFactorization.algebraMap_relLift_apply φ b

/-- The lift really factors the generic map. -/
theorem toAlgHom_comp_normalizationLift (φ : ringNormalizationIn A L →ₐ[A] F) :
    (IsScalarTower.toAlgHom A R F).comp (normalizationLift (R := R) φ) = φ :=
  IntegralFactorization.toAlgHom_comp_relLift φ

/-- **Uniqueness of the chartwise lift** — the clause that makes chartwise lifts
agree on overlaps, and hence glue. -/
theorem normalizationLift_unique (φ : ringNormalizationIn A L →ₐ[A] F)
    (ψ : ringNormalizationIn A L →ₐ[A] R)
    (hψ : (IsScalarTower.toAlgHom A R F).comp ψ = φ) :
    ψ = normalizationLift (R := R) φ :=
  IntegralFactorization.relLift_unique φ ψ hψ

/-- **The chartwise normalization-lifting theorem**, in the `∃!` shape the
gluing argument consumes. -/
theorem existsUnique_normalizationLift (φ : ringNormalizationIn A L →ₐ[A] F) :
    ∃! ψ : ringNormalizationIn A L →ₐ[A] R,
      (IsScalarTower.toAlgHom A R F).comp ψ = φ :=
  IntegralFactorization.existsUnique_relLift φ

end NormalizationChartLifting
end VasiuICM

#print axioms VasiuICM.NormalizationChartLifting.normalizationLift
#print axioms VasiuICM.NormalizationChartLifting.existsUnique_normalizationLift
