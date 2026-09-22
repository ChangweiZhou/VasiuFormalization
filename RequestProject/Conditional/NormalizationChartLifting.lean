import RequestProject.Foundations.IntegralFactorization
import RequestProject.Concrete.AffineNormalization
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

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

/-! ## The chart lift as a morphism of schemes

`existsUnique_inLift` is an algebra statement.  To feed it to a gluing argument
(`AlgebraicGeometry.Scheme.OpenCover.glueMorphisms`) it has to be a morphism of
schemes over the base, with the corresponding uniqueness.

On an affine chart that is exactly `Spec` of the algebra lift.  Uniqueness
transfers because `Scheme.Spec` is fully faithful, so two morphisms of affine
schemes agreeing as ring maps are equal.

This is the chart-level input to the gluing argument, not the gluing argument
itself: covering a general normal test scheme by affines and gluing these lifts
is still to be done, and until then `NormalizationLiftsHealthyRegular` remains
an input of `NormalizationFirstEP.hasExtensionProperty_normalization`. -/

section SchemeLevel

open AlgebraicGeometry CategoryTheory

variable {A : Type u} [CommRing A]
variable {L : Type u} [CommRing L] [Algebra A L]
variable {R : Type u} [CommRing R] [Algebra A R]
variable {F : Type u} [CommRing F] [Algebra R F] [IsIntegrallyClosedIn R F]
variable [Algebra A F] [IsScalarTower A R F]

/-- **The chart lift, as a morphism of affine schemes.**

`Spec` of the algebra lift: a morphism from the affine test chart to the affine
normalization. -/
noncomputable def specChartLift (φ : ringNormalizationIn A L →ₐ[A] F) :
    Spec (CommRingCat.of R) ⟶ specNormalizationIn A L :=
  Spec.map (CommRingCat.ofHom
    (IntegralFactorization.inLift (R := R) φ).toRingHom)

/-- The chart lift lies over the base: it is a morphism of `Spec A`-schemes. -/
theorem specChartLift_over (φ : ringNormalizationIn A L →ₐ[A] F) :
    specChartLift (R := R) φ ≫ normalizationMorphism A L =
      Spec.map (CommRingCat.ofHom (algebraMap A R)) := by
  rw [specChartLift, normalizationMorphism, ← Spec.map_comp]
  congr 1
  ext a
  exact (IntegralFactorization.inLift (R := R) φ).commutes a

/-- **Uniqueness of the chart lift at the level of schemes.**

Two morphisms of affine schemes whose ring maps induce the same map into `F`
are equal, because `Scheme.Spec` is fully faithful and `R → F` is injective. -/
theorem specChartLift_unique (φ : ringNormalizationIn A L →ₐ[A] F)
    (ψ : ringNormalizationIn A L →ₐ[A] R)
    (hψ : (IsScalarTower.toAlgHom A R F).comp ψ = φ) :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) = specChartLift (R := R) φ := by
  rw [specChartLift]
  congr 2
  exact congrArg AlgHom.toRingHom (IntegralFactorization.inLift_unique φ ψ hψ)

end SchemeLevel

end NormalizationChartLifting
end VasiuICM

#print axioms VasiuICM.NormalizationChartLifting.normalizationLift
#print axioms VasiuICM.NormalizationChartLifting.existsUnique_normalizationLift
#print axioms VasiuICM.NormalizationChartLifting.specChartLift
#print axioms VasiuICM.NormalizationChartLifting.specChartLift_unique
