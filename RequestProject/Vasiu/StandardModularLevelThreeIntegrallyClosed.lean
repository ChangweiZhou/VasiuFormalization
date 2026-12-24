import RequestProject.Vasiu.StandardModularLevelThreePolynomialPresentation
import RequestProject.Vasiu.StandardModularCyclotomicOrderIntegrallyClosed
import RequestProject.Vasiu.StandardModularIntegralLevelThreeProduction
import RequestProject.Concrete.AffineNormalization

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-!
# The integral fine level-three model is normal, hence its own normalization

Informal source references.

* `Va3_src/Va3_2003.tex`, 6.1.2 (and `GST_src`, §8.2.3): the Hodge-cover
  integral model is *the normalization of `𝓜_{O_(v₁)}` in the ring of fractions
  of `Sh_{H₁}(G₁,X₁)`*.
* `Vasiu_integral_models_streamlined.tex`, §8.1–§8.2: the same normalization
  step in the streamlined write-up.

To evaluate that construction at the fixed modular objects one needs to know
that the integral fine level-three model is already **normal in its generic
fibre**, i.e. that its coordinate algebra over `O_(v)` is integrally closed in
the coordinate algebra over `ℚ`.  This module proves exactly that:

* `isIntegrallyClosedIn_of_isLocalization` — general: an integrally closed
  domain is integrally closed in any localization of itself at a submonoid of
  non-zerodivisors;
* `denomPoly_ne_zero`, `isDomain_coordinateRing`,
  `isIntegrallyClosed_coordinateRing` — the level-three coordinate algebra over
  a base whose cyclotomic order `R[ζ₃]` is an integrally closed domain is
  itself an integrally closed domain.  The proof is the structure theorem
  `StandardModularLevelThreePolynomialPresentation.coordinateRingEquiv`
  (a localization of the polynomial algebra `R[ζ₃][X]`) together with Mathlib's
  normality of polynomial rings and of localizations;
* `modular_isIntegrallyClosed_extension` — at the fixed modular arithmetic base
  `O_(v) = ℤ_(p)`, `p ≥ 5`, the cyclotomic order `O_(v)[ζ₃]` is an integrally
  closed domain (from the already proved integral-closedness clause of
  `StandardModularCyclotomicOrderIntegrallyClosed` and the fact that
  `ℚ(ζ₃) = ℚ[X]/(X²+X+1)` is a field);
* `modular_ringNormalizationIn_eq_bot` — **the source's normalization of the
  fixed integral fine level-three model in its generic fibre is trivial**: the
  integral closure of `CoordinateRing O_(v)` in `CoordinateRing ℚ` is
  `CoordinateRing O_(v)` itself.

This is the ring-theoretic input to the scheme-level statement that Va3 6.1.2's
normalization morphism is an isomorphism at the fixed modular boundary.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularLevelThreeIntegrallyClosed

open StandardModularIntegralLevelThree StandardModularIntegralComponentBase
open StandardModularLevelThreePolynomialPresentation
open Polynomial

/-! ## 1. Integrally closed in a localization -/

/-- **An integrally closed domain is integrally closed in every localization of
itself at a submonoid of non-zerodivisors.**  This is the general form of the
statement that the source's normalization of an integral model in its generic
fibre is trivial when the model is normal. -/
theorem isIntegrallyClosedIn_of_isLocalization {A : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] (L : Type) [CommRing L] [Algebra A L] (M : Submonoid A)
    [IsLocalization M L] (hM : M ≤ nonZeroDivisors A) : IsIntegrallyClosedIn A L := by
  haveI : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L hM
  letI : Algebra L (FractionRing A) :=
    (IsLocalization.lift (M := M) (S := L) (g := algebraMap A (FractionRing A))
      (fun y => IsLocalization.map_units (FractionRing A)
        (⟨(y : A), hM y.2⟩ : nonZeroDivisors A))).toAlgebra
  haveI : IsScalarTower A L (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq (fun a => (IsLocalization.lift_eq _ a).symm)
  haveI : IsFractionRing L (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M L (FractionRing A)
  refine AlgHom.isIntegrallyClosedIn (IsScalarTower.toAlgHom A L (FractionRing A))
    (IsFractionRing.injective L (FractionRing A)) ?_
  exact (isIntegrallyClosed_iff_isIntegrallyClosedIn (FractionRing A)).mp inferInstance

/-! ## 2. Normality of the level-three coordinate algebra over a general base -/

section General

variable (O : Type) [CommRing O]

/-- If `3 ≠ 0` in the cyclotomic order then `ζ² ≠ 1`: otherwise `ζ = -2` and
the cyclotomic relation forces `3 = 0`. -/
theorem zetaExt_sq_sub_one_ne_zero (h3 : (3 : Extension O) ≠ 0) :
    zetaExt O ^ 2 - 1 ≠ 0 := by
  intro h
  apply h3
  have hz : zetaExt O ^ 2 = 1 := by linear_combination h
  have hc := zetaExt_cyclotomic O
  have hzeta : zetaExt O = -2 := by linear_combination hc - hz
  have h4 : (4 : Extension O) = 1 := by rw [← hz, hzeta]; ring
  linear_combination h4

theorem cPoly_coeff_one : (cPoly O).coeff 1 = zetaExt O ^ 2 - 1 := by
  rw [cPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]

theorem cPoly_ne_zero (h3 : (3 : Extension O) ≠ 0) : cPoly O ≠ 0 := by
  intro h0
  apply zetaExt_sq_sub_one_ne_zero O h3
  have h := cPoly_coeff_one O
  rw [h0] at h
  simpa using! h.symm

/-- The normal form of the universal coefficient `a₃` in the polynomial
presentation. -/
theorem a3Poly_eq :
    a3Poly O = C (-3 * (zetaExt O ^ 2 - 1) ^ 2 - 3 * (zetaExt O ^ 2 - 1)) * X ^ 2
      + C (-1) * X := by
  unfold a3Poly cPoly bPoly
  simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat, map_one]
  ring

theorem a3Poly_coeff_one : (a3Poly O).coeff 1 = -1 := by
  rw [a3Poly_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X_one]
  norm_num

theorem a3Poly_ne_zero [Nontrivial (Extension O)] : a3Poly O ≠ 0 := by
  intro h0
  have h := a3Poly_coeff_one O
  rw [h0] at h
  simp at h

theorem smoothPoly_ne_zero [Nontrivial (Extension O)] : smoothPoly O ≠ 0 := by
  intro h0
  have h := congrArg (fun q : (Extension O)[X] => q.eval 0) h0
  simp [smoothPoly, a1Poly, a3Poly, cPoly, bPoly] at h
  have h' : (-1 : Extension O) = 0 := by linear_combination h
  exact one_ne_zero (neg_eq_zero.mp h')

/-- The inverted denominator of the level-three presentation is a nonzero
polynomial over the cyclotomic order. -/
theorem denomPoly_ne_zero [IsDomain (Extension O)] (h3 : (3 : Extension O) ≠ 0) :
    denomPoly O ≠ 0 :=
  mul_ne_zero (mul_ne_zero (cPoly_ne_zero O h3) (a3Poly_ne_zero O)) (smoothPoly_ne_zero O)

theorem powers_denomPoly_le [IsDomain (Extension O)] (h3 : (3 : Extension O) ≠ 0) :
    Submonoid.powers (denomPoly O) ≤ nonZeroDivisors ((Extension O)[X]) :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (denomPoly_ne_zero O h3)

/-- **The level-three coordinate algebra is a domain** whenever the cyclotomic
order of the base is. -/
theorem isDomain_coordinateRing [IsDomain (Extension O)] (h3 : (3 : Extension O) ≠ 0) :
    IsDomain (CoordinateRing O) := by
  haveI : IsDomain (PolyModel O) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (PolyModel O) (powers_denomPoly_le O h3)
  exact Function.Injective.isDomain (coordinateRingEquiv O).toRingHom
    (coordinateRingEquiv O).injective

/-- **The level-three coordinate algebra is integrally closed** whenever the
cyclotomic order of the base is an integrally closed domain: it is a
localization of the polynomial algebra over that order. -/
theorem isIntegrallyClosed_coordinateRing [IsDomain (Extension O)]
    [IsIntegrallyClosed (Extension O)] (h3 : (3 : Extension O) ≠ 0) :
    IsIntegrallyClosed (CoordinateRing O) := by
  haveI : IsIntegrallyClosed (PolyModel O) :=
    isIntegrallyClosed_of_isLocalization (PolyModel O) (Submonoid.powers (denomPoly O))
      (powers_denomPoly_le O h3)
  exact IsIntegrallyClosed.of_equiv (coordinateRingEquiv O).symm

/-- The structure map of the level-three coordinate algebra is injective. -/
theorem algebraMap_coordinateRing_injective [Nontrivial O] [IsDomain (Extension O)]
    (h3 : (3 : Extension O) ≠ 0) :
    Function.Injective (algebraMap O (CoordinateRing O)) := by
  have hloc : Function.Injective (algebraMap ((Extension O)[X]) (PolyModel O)) :=
    IsLocalization.injective (PolyModel O) (powers_denomPoly_le O h3)
  have hbase : Function.Injective (baseHom O) := by
    intro x y hxy
    exact structureMap_injective O (Polynomial.C_injective (hloc hxy))
  intro x y hxy
  apply hbase
  rw [← toPolyModel_algebraMap_base, ← toPolyModel_algebraMap_base, hxy]

end General

/-! ## 3. The fixed modular arithmetic base -/

section Modular

open ModularCurveLiteralSemantics StandardModularIntegralLevelThreeProduction
open StandardModularLevelThreeGenericScheme

variable (p : ℕ) (hp : p.Prime)

/-- `2` is a unit of the modular reflex-prime local ring when `p ≥ 5`; the
companion of `StandardModularIntegralLevelThreeProduction.three_isUnit`. -/
theorem two_isUnit (five_le_p : 5 ≤ p) : IsUnit (2 : (basePrime p hp).localRing) := by
  have hmem : (2 : ℤ) ∈ intPrimeCompl p hp := by
    rw [mem_intPrimeCompl_iff]
    intro hdvd
    have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd
    omega
  have h1 : IsUnit (algebraMap ℤ (IntLocalizedAt p hp) 2) :=
    IsLocalization.map_units (IntLocalizedAt p hp) ⟨2, hmem⟩
  rw [map_ofNat] at h1
  have h2 := h1.map (modularBasePrimeRingEquiv p hp).symm
  rwa [map_ofNat] at h2

/-- The modular reflex-prime local ring is a domain. -/
instance modularLocalRing_isDomain : IsDomain ((basePrime p hp).localRing) :=
  Function.Injective.isDomain (localRingToRat p hp) (localRingToRat_injective p hp)

/-- The modular reflex-prime local ring is integrally closed: it is a subring
of `ℚ` with fraction field `ℚ`, and `ℤ_(p)` is integrally closed. -/
instance modularLocalRing_isIntegrallyClosed :
    IsIntegrallyClosed ((basePrime p hp).localRing) := by
  haveI : IsIntegrallyClosed (IntLocalizedAt p hp) := by
    refine isIntegrallyClosed_of_isLocalization (IntLocalizedAt p hp) (intPrimeCompl p hp) ?_
    intro x hx
    rw [mem_nonZeroDivisors_iff_ne_zero]
    rintro rfl
    rw [mem_intPrimeCompl_iff] at hx
    exact hx (dvd_zero _)
  exact IsIntegrallyClosed.of_equiv (modularBasePrimeRingEquiv p hp).symm

/-- The rational cyclotomic order `ℚ[X]/(X²+X+1)` is a field. -/
instance rationalExtension_field : Field (Extension ℚ) := by
  haveI : Fact (Irreducible (StandardModularIntegralComponentBase.polynomial ℚ)) :=
    ⟨StandardModularComponentField.polynomial_irreducible⟩
  exact AdjoinRoot.instField

/-- **The integral cyclotomic order at the fixed modular base is an integrally
closed domain.**

The integral-closedness clause is
`StandardModularCyclotomicOrderIntegrallyClosed.mem_range_extMap_of_isIntegral`
at `R = O_(v)`, `S = ℚ`, and the ambient ring `ℚ(ζ₃)` is a field. -/
theorem modular_isIntegrallyClosed_extension (five_le_p : 5 ≤ p) :
    IsDomain (Extension ((basePrime p hp).localRing)) ∧
      IsIntegrallyClosed (Extension ((basePrime p hp).localRing)) := by
  letI : Algebra (Extension ((basePrime p hp).localRing)) (Extension ℚ) :=
    (StandardModularCyclotomicOrderIntegrallyClosed.extMap
      ((basePrime p hp).localRing) ℚ).toRingHom.toAlgebra
  have hmapeq : ∀ x : Extension ((basePrime p hp).localRing),
      algebraMap (Extension ((basePrime p hp).localRing)) (Extension ℚ) x =
        StandardModularCyclotomicOrderIntegrallyClosed.extMap
          ((basePrime p hp).localRing) ℚ x := fun _ => rfl
  have hinj : Function.Injective
      (algebraMap (Extension ((basePrime p hp).localRing)) (Extension ℚ)) :=
    StandardModularCyclotomicOrderIntegrallyClosed.extMap_injective _ _
      (localRingToRat_injective p hp)
  haveI hdom : IsDomain (Extension ((basePrime p hp).localRing)) :=
    Function.Injective.isDomain
      (StandardModularCyclotomicOrderIntegrallyClosed.extMap
        ((basePrime p hp).localRing) ℚ).toRingHom hinj
  haveI : IsScalarTower ((basePrime p hp).localRing)
      (Extension ((basePrime p hp).localRing)) (Extension ℚ) :=
    IsScalarTower.of_algebraMap_eq (fun x =>
      ((StandardModularCyclotomicOrderIntegrallyClosed.extMap
        ((basePrime p hp).localRing) ℚ).commutes x).symm)
  haveI : FaithfulSMul (Extension ((basePrime p hp).localRing)) (Extension ℚ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  haveI : IsIntegrallyClosedIn (Extension ((basePrime p hp).localRing)) (Extension ℚ) := by
    rw [isIntegrallyClosedIn_iff]
    refine ⟨hinj, ?_⟩
    intro x hx
    have hxO : IsIntegral ((basePrime p hp).localRing) x := by
      haveI : Algebra.IsIntegral ((basePrime p hp).localRing)
          (Extension ((basePrime p hp).localRing)) :=
        Algebra.IsIntegral.of_finite _ _
      exact isIntegral_trans x hx
    obtain ⟨y, hy⟩ :=
      StandardModularCyclotomicOrderIntegrallyClosed.mem_range_extMap_of_isIntegral
        ((basePrime p hp).localRing) ℚ (two_isUnit p hp five_le_p)
        (three_isUnit p hp five_le_p)
        (fun t ht => IsIntegrallyClosed.isIntegral_iff.mp ht) x hxO
    exact ⟨y, by rw [hmapeq]; exact hy⟩
  exact ⟨hdom, IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn
    (Extension ((basePrime p hp).localRing)) (Extension ℚ)⟩

/-- `3` is nonzero in the integral cyclotomic order at the fixed modular base. -/
theorem modular_three_ne_zero (five_le_p : 5 ≤ p) :
    (3 : Extension ((basePrime p hp).localRing)) ≠ 0 := by
  haveI : Nontrivial ((basePrime p hp).localRing) := inferInstance
  intro h
  have h3 : (3 : (basePrime p hp).localRing) = 0 := by
    apply structureMap_injective ((basePrime p hp).localRing)
    rw [map_ofNat, map_zero]
    exact h
  have := three_isUnit p hp five_le_p
  rw [h3] at this
  exact (not_isUnit_zero) this

/-- **The fixed integral fine level-three coordinate algebra is an integrally
closed domain.** -/
theorem modular_isIntegrallyClosed_coordinateRing (five_le_p : 5 ≤ p) :
    IsDomain (CoordinateRing ((basePrime p hp).localRing)) ∧
      IsIntegrallyClosed (CoordinateRing ((basePrime p hp).localRing)) := by
  obtain ⟨hdom, hic⟩ := modular_isIntegrallyClosed_extension p hp five_le_p
  haveI := hdom
  haveI := hic
  exact ⟨isDomain_coordinateRing _ (modular_three_ne_zero p hp five_le_p),
    isIntegrallyClosed_coordinateRing _ (modular_three_ne_zero p hp five_le_p)⟩

/-- The image of the nonzero divisors of the arithmetic base consists of
nonzero divisors of the level-three coordinate algebra. -/
theorem algebraMapSubmonoid_le (five_le_p : 5 ≤ p) :
    Algebra.algebraMapSubmonoid (CoordinateRing ((basePrime p hp).localRing))
        (nonZeroDivisors ((basePrime p hp).localRing))
      ≤ nonZeroDivisors (CoordinateRing ((basePrime p hp).localRing)) := by
  obtain ⟨hdom, -⟩ := modular_isIntegrallyClosed_extension p hp five_le_p
  haveI := hdom
  haveI := (modular_isIntegrallyClosed_coordinateRing p hp five_le_p).1
  rintro _ ⟨m, hm, rfl⟩
  have hm' : m ≠ 0 := by simpa using! hm
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  rw [← map_zero (algebraMap ((basePrime p hp).localRing)
    (CoordinateRing ((basePrime p hp).localRing)))] at h0
  exact hm' (algebraMap_coordinateRing_injective ((basePrime p hp).localRing)
    (modular_three_ne_zero p hp five_le_p) h0)

/-- **Va3 6.1.2's normalization is trivial at the fixed integral fine
level-three model**: the integral closure of the level-three coordinate algebra
over `O_(v)` in the level-three coordinate algebra over `ℚ` — that is, in its
own generic fibre — is the algebra itself. -/
theorem modular_ringNormalizationIn_eq_bot (five_le_p : 5 ≤ p) :
    AffineNormalization.ringNormalizationIn
        (CoordinateRing ((basePrime p hp).localRing)) (CoordinateRing ℚ) = ⊥ := by
  obtain ⟨hdom, hic⟩ := modular_isIntegrallyClosed_coordinateRing p hp five_le_p
  haveI := hdom
  haveI := hic
  haveI := isLocalization_coordinateRing ((basePrime p hp).localRing)
    (nonZeroDivisors ((basePrime p hp).localRing)) ℚ
  have hle := algebraMapSubmonoid_le p hp five_le_p
  haveI : IsIntegrallyClosedIn (CoordinateRing ((basePrime p hp).localRing))
      (CoordinateRing ℚ) :=
    isIntegrallyClosedIn_of_isLocalization (CoordinateRing ℚ)
      (Algebra.algebraMapSubmonoid (CoordinateRing ((basePrime p hp).localRing))
        (nonZeroDivisors ((basePrime p hp).localRing))) hle
  exact (IsIntegrallyClosedIn.integralClosure_eq_bot_iff (CoordinateRing ℚ)
    (IsLocalization.injective (CoordinateRing ℚ) hle)).mpr inferInstance

/-- The structure map of the fixed integral level-three coordinate algebra into
its generic fibre is injective. -/
theorem modular_algebraMap_coordinateRing_injective (five_le_p : 5 ≤ p) :
    Function.Injective (algebraMap (CoordinateRing ((basePrime p hp).localRing))
      (CoordinateRing ℚ)) := by
  obtain ⟨hdom, -⟩ := modular_isIntegrallyClosed_coordinateRing p hp five_le_p
  haveI := hdom
  haveI := isLocalization_coordinateRing ((basePrime p hp).localRing)
    (nonZeroDivisors ((basePrime p hp).localRing)) ℚ
  exact IsLocalization.injective (CoordinateRing ℚ) (algebraMapSubmonoid_le p hp five_le_p)

end Modular

end StandardModularLevelThreeIntegrallyClosed
end VasiuICM
