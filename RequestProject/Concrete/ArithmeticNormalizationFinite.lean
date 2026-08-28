import RequestProject.Concrete.AffineNormalization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Finiteness of the affine normalization in the arithmetic situations of Va3

## The source clauses being formalized

* **[Va3, proof of Prop. 3.4.1]** — "As `𝒮ᵢ` is an excellent scheme (it is of finite type over
  `O_(v)`), we get that `𝒫ᵢ` is finite over `𝒮ᵢ`".  This is the *only* place in the argument
  where finiteness of a normalization morphism is asserted, and the hypotheses Vasiu has
  available there are: the base is `O_(v)` (a localization of the ring of integers `O_E` of a
  number field at a prime `v`, hence a discrete valuation ring of mixed characteristic with
  fraction field of characteristic `0`), `𝒮ᵢ` is a *reduced* (indeed integral) scheme of finite
  type over `O_(v)`, `𝒫ᵢ` is integral over `𝒮ᵢ`, and both have the *same generic fibre*, i.e.
  the generic ring extension is finite.
* **[Va3, 6.1.2]** — the normalization of `𝓜_{O_(v₁)}` in the ring of fractions `𝓡` of
  `Sh_{H₁}(G₁,X₁)`; here the base model `𝓜_{O_(v₁)}` is a *smooth*, in particular normal,
  `O_(v₁)`-scheme, and `𝓡` is a finite extension of its ring of fractions.
* **[Va3, 6.2.3]** / **[Va3, 3.2.9]** — the normalization of `ℤ_{(p)}` in the reflex field
  `E(G,X)`, and the normalization `O_(v)` of `ℤ_{(p)}` in `E`.
* **[GST, ST.tex §8.2.3]** — "The morphism `𝓝 → 𝓜_{O_(v)}` of `O_(v)`-schemes is finite, cf.
  [Va3, proof of Prop. 3.4.1]".

## What is proved here

The ring-theoretic engine is Mathlib's

  `IsIntegralClosure.finite A K L C` :
     `A` a Noetherian integrally closed domain, `K = Frac A`, `L/K` finite separable
     ⟹ the integral closure of `A` in `L` is a finite `A`-module,

which is exactly the classical Krull–Akizuki-free "N-1 for normal Noetherian domains in
separable extensions".  In the arithmetic situation of Va3 the fraction fields all have
characteristic `0`, so the separability hypothesis is *automatic*; this is recorded
explicitly.

On top of it we prove a transfer principle along an **integral base extension**
(`moduleFinite_ringNormalizationIn_of_isIntegral_base`): the normalization of `A` in `L` is
computed by the normalization of any subring `P ⊆ A` over which `A` is integral.  This yields
finiteness for all rings which are integral (e.g. module-finite) over an arithmetic base,
with **no normality assumption on `A` itself**.

## Main theorems

* `moduleFinite_ringNormalizationIn_of_isIntegrallyClosed` — the core theorem.
* `moduleFinite_ringNormalizationIn_charZero` — the char-`0` form, no separability hypothesis.
* `moduleFinite_ringNormalizationIn_of_isIntegral_base` — transfer along an integral base.
* `moduleFinite_ringNormalizationIn_dedekind` — case A: an arithmetic Dedekind/DVR base.
* `moduleFinite_ringNormalizationIn_localization` — case A′: the localization `O_(v)` of a
  Dedekind domain at a prime, i.e. Vasiu's arithmetic base.
* `moduleFinite_ringNormalizationIn_of_isIntegral_dedekind` — case B: any algebra integral
  (e.g. module-finite) over such a base.
* `moduleFinite_ringNormalizationIn_polynomial` — case C: the polynomial algebra `O[X]` over
  an arithmetic Dedekind base, and `moduleFinite_ringNormalizationIn_localization_polynomial`
  for its localizations: finite-type arithmetic algebras which are normal.
* `finite_algebraMap_ringNormalizationIn` — the `RingHom.Finite` form consumed by the scheme
  layer.

## What is *not* proved here

Vasiu's `𝒮ᵢ` in the proof of 3.4.1 is a finite-type `O_(v)`-scheme which is only assumed
*reduced*; deducing finiteness of its normalization uses the Nagata (N-2 / excellence)
property of `ℤ_{(p)}`-algebras of finite type.  Pinned Mathlib contains no Nagata/Japanese/
excellent-ring theory at all, so that case is **not** covered by the theorems below; what is
covered is every case in which the chart ring is *normal* (Vasiu's smooth models `𝓜_{O_(v)}`,
the base `O_(v)` itself, polynomial and localized algebras over it) or *integral over a normal
arithmetic base*.  See `FINITE_ARITHMETIC_NORMALIZATION_REPORT.md`.
-/

namespace VasiuICM.ArithmeticNormalization

open VasiuICM.AffineNormalization

/-! ## 1. The core ring theorem -/

/-- **The exact ring theorem which proves finiteness of the normalization.**

If the base `A` is a Noetherian integrally closed domain with fraction field `K`, and the
specified generic algebra `L` is a finite separable extension of `K`, then the normalization
`A^nor = integralClosure A L` of `A` in `L` is a **finite** `A`-module.

This is the affine content of "the morphism `𝓝 → 𝓜_{O_(v)}` of `O_(v)`-schemes is finite"
([Va3, proof of Prop. 3.4.1], quoted in [GST, ST.tex §8.2.3]) in the case where the base model
is normal — which is the case of [Va3, 6.1.2], where `𝓜_{O_(v₁)}` is smooth over `O_(v₁)`. -/
theorem moduleFinite_ringNormalizationIn_of_isIntegrallyClosed
    (A : Type*) (K : Type*) (L : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [Algebra A L] [IsScalarTower A K L] :
    Module.Finite A (ringNormalizationIn A L) :=
  IsIntegralClosure.finite A K L (integralClosure A L)

/-- **The characteristic-zero form of the core theorem.**  In the arithmetic situation of Va3
all the fraction fields in play contain `ℚ` (the bases are flat `ℤ_{(p)}`-algebras which are
domains), so the separability hypothesis of
`moduleFinite_ringNormalizationIn_of_isIntegrallyClosed` is automatic and only *finiteness*
of the generic extension `L/K` is required — which is precisely what [Va3, proof of
Prop. 3.4.1] has available ("`𝒫ᵢ` … has the same generic fibre as `𝒮ᵢ`"). -/
theorem moduleFinite_ringNormalizationIn_charZero
    (A : Type*) (K : Type*) (L : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Algebra A L] [IsScalarTower A K L] :
    Module.Finite A (ringNormalizationIn A L) :=
  moduleFinite_ringNormalizationIn_of_isIntegrallyClosed A K L

/-! ## 2. Transfer along an integral base extension -/

/-- **The normalization only depends on the base up to integral extensions.**  If `A` is an
integral `P`-algebra inside `L`, then an element of `L` is integral over `A` if and only if it
is integral over `P`; hence `A^nor` and `P^nor` have the same underlying set.

This is the algebraic form of the step "`𝒫ᵢ` is integral over `𝒮ᵢ`" in [Va3, proof of
Prop. 3.4.1]. -/
theorem restrictScalars_ringNormalizationIn (P A L : Type*) [CommRing P] [CommRing A]
    [CommRing L] [Algebra P A] [Algebra A L] [Algebra P L] [IsScalarTower P A L]
    [Algebra.IsIntegral P A] :
    Subalgebra.restrictScalars P (ringNormalizationIn A L) = ringNormalizationIn P L := by
  ext x
  simp only [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact ⟨fun hx => isIntegral_trans x hx, fun hx => hx.tower_top⟩

/-- **Transfer of finiteness along an integral base extension.**  If `A` is an integral
`P`-algebra and the normalization of `P` in `L` is a finite `P`-module, then the normalization
of `A` in `L` is a finite `A`-module.

No normality and no Noetherian hypothesis is imposed on `A`: all the finiteness comes from the
arithmetic base `P`.  This is what makes the theorems below applicable to the coordinate rings
of a **finite cover** of an arithmetic base, which need not be normal. -/
theorem moduleFinite_ringNormalizationIn_of_isIntegral_base (P A L : Type*) [CommRing P]
    [CommRing A] [CommRing L] [Algebra P A] [Algebra A L] [Algebra P L] [IsScalarTower P A L]
    [Algebra.IsIntegral P A] (h : Module.Finite P (ringNormalizationIn P L)) :
    Module.Finite A (ringNormalizationIn A L) := by
  have e := Subalgebra.equivOfEq _ _ (restrictScalars_ringNormalizationIn P A L)
  have h2 : Module.Finite P (Subalgebra.restrictScalars P (ringNormalizationIn A L)) :=
    Module.Finite.equiv e.toLinearEquiv.symm
  have h3 : Module.Finite P (ringNormalizationIn A L) := h2
  exact Module.Finite.of_restrictScalars_finite P A (ringNormalizationIn A L)

/-! ## 3. Case A: an arithmetic Dedekind (in particular discrete valuation) base -/

/-- **Case A: the arithmetic base itself.**  For a Dedekind domain `O` whose fraction field `K`
has characteristic `0` — e.g. the ring of integers `O_E` of a number field, `ℤ_{(p)}`, or a
discrete valuation ring `O_(v)` of mixed characteristic — and a finite extension `L` of `K`,
the normalization of `O` in `L` is a finite `O`-module.

This covers the normalizations of [Va3, 3.2.9] and [Va3, 6.2.3]: "the normalization of
`ℤ_{(p)}` in `E(G,X)`", and "the normalization of `O_(v_T)` in `Sh_{H_T}(T,\{h\})`". -/
theorem moduleFinite_ringNormalizationIn_dedekind
    (O : Type*) (K : Type*) (L : Type*) [CommRing O] [IsDedekindDomain O] [Field K] [CharZero K]
    [Algebra O K] [IsFractionRing O K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra O L] [IsScalarTower O K L] :
    Module.Finite O (ringNormalizationIn O L) :=
  moduleFinite_ringNormalizationIn_charZero O K L

/-- **Case A′: the localization `O_(v)` actually used by Vasiu.**  Let `O` be a Dedekind domain
with fraction field `K` of characteristic `0` (e.g. `O = O_E` for a number field `E`), and let
`O_M` be a localization of `O` at a multiplicative set of nonzero elements — for `M = v.primeCompl`
this is exactly Vasiu's `O_(v)`, and for `M = ℤ ∖ pℤ` it is `ℤ_{(p)}`.  Then the normalization of
`O_M` in a finite extension `L` of `K` is a finite `O_M`-module.

So the finiteness theorem **survives the localization `O_E → O_(v)`** used throughout
[Va3, §3.2, §6.1–6.2]. -/
theorem moduleFinite_ringNormalizationIn_localization
    (O : Type*) (K : Type*) (L : Type*) (Om : Type*) [CommRing O] [IsDedekindDomain O]
    (M : Submonoid O) (hM : M ≤ nonZeroDivisors O) [CommRing Om] [Algebra O Om]
    [IsLocalization M Om] [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
    [Algebra Om K] [IsScalarTower O Om K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra Om L] [IsScalarTower Om K L] :
    Module.Finite Om (ringNormalizationIn Om L) := by
  haveI : IsDomain Om := IsLocalization.isDomain_of_le_nonZeroDivisors Om hM
  haveI : IsDedekindDomain Om := IsLocalization.isDedekindDomain O hM Om
  haveI : IsFractionRing Om K := IsFractionRing.isFractionRing_of_isLocalization M Om K hM
  exact moduleFinite_ringNormalizationIn_dedekind Om K L

/-! ## 4. Case B: algebras integral over an arithmetic base -/

/-- **Case B: finite (more generally, integral) algebras over an arithmetic Dedekind base.**
If `A` is an integral algebra over a Dedekind domain `O` with fraction field `K` of
characteristic `0`, and `L` is a finite extension of `K` which is an `A`-algebra compatibly,
then the normalization of `A` in `L` is a finite `A`-module.

`A` is **not** assumed normal, nor even Noetherian: this is the situation of a chart of a
finite cover of `Spec O_(v)`, e.g. of the finite level structures in [Va3, 6.1.2]. -/
theorem moduleFinite_ringNormalizationIn_of_isIntegral_dedekind
    (O : Type*) (A : Type*) (K : Type*) (L : Type*) [CommRing O] [IsDedekindDomain O]
    [CommRing A] [Algebra O A] [Algebra.IsIntegral O A] [Field K] [CharZero K] [Algebra O K]
    [IsFractionRing O K] [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra O L]
    [IsScalarTower O K L] [Algebra A L] [IsScalarTower O A L] :
    Module.Finite A (ringNormalizationIn A L) :=
  moduleFinite_ringNormalizationIn_of_isIntegral_base O A L
    (moduleFinite_ringNormalizationIn_dedekind O K L)

/-! ## 5. Case C: normal finite-type algebras over an arithmetic base -/

/-- **Case C: the polynomial algebra over an arithmetic base.**  `O[X]` is a Noetherian
integrally closed domain as soon as `O` is, so the normalization of `O[X]` in a finite
separable extension of its fraction field is finite over `O[X]`.

This is the first genuinely *finite-type* (relative dimension `1`) arithmetic case; note that
it is obtained from the core theorem exactly because `O[X]` is **normal**. -/
theorem moduleFinite_ringNormalizationIn_polynomial
    (O : Type*) (K : Type*) (L : Type*) [CommRing O] [IsDomain O] [IsNoetherianRing O]
    [IsIntegrallyClosed O] [Field K] [Algebra (Polynomial O) K] [IsFractionRing (Polynomial O) K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra (Polynomial O) L] [IsScalarTower (Polynomial O) K L] :
    Module.Finite (Polynomial O) (ringNormalizationIn (Polynomial O) L) :=
  moduleFinite_ringNormalizationIn_of_isIntegrallyClosed (Polynomial O) K L

/-- **Case C′: localizations of normal finite-type arithmetic algebras.**  A localization of a
Noetherian integrally closed domain `A` at a multiplicative set of nonzero elements is again
Noetherian and integrally closed, so the normalization of an affine chart
`A[1/f]` of a normal arithmetic model, in a finite separable extension of its function field,
is finite.  Together with §6 below this covers every chart of a *normal* model such as Vasiu's
`𝓜_{O_(v)}`. -/
theorem moduleFinite_ringNormalizationIn_localization_normal
    (A : Type*) (Af : Type*) (K : Type*) (L : Type*) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (M : Submonoid A) (hM : M ≤ nonZeroDivisors A)
    [CommRing Af] [Algebra A Af] [IsLocalization M Af] [Field K] [Algebra Af K]
    [IsFractionRing Af K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [Algebra Af L] [IsScalarTower Af K L] :
    Module.Finite Af (ringNormalizationIn Af L) := by
  haveI : IsDomain Af := IsLocalization.isDomain_of_le_nonZeroDivisors Af hM
  haveI : IsNoetherianRing Af := IsLocalization.isNoetherianRing M Af inferInstance
  haveI : IsIntegrallyClosed Af := isIntegrallyClosed_of_isLocalization Af M hM
  exact moduleFinite_ringNormalizationIn_of_isIntegrallyClosed Af K L

/-! ## 6. The `RingHom.Finite` form consumed by the scheme layer -/

/-- The module-finiteness of the normalization, restated as finiteness of the actual structural
ring homomorphism `A → A^nor`.  This is the form in which the scheme-level layer
(`RequestProject/Conditional/ArithmeticSchemeNormalizationFinite.lean`) consumes it. -/
theorem finite_algebraMap_ringNormalizationIn (A L : Type*) [CommRing A] [CommRing L]
    [Algebra A L] (h : Module.Finite A (ringNormalizationIn A L)) :
    (algebraMap A (ringNormalizationIn A L)).Finite :=
  RingHom.finite_algebraMap.mpr h

end VasiuICM.ArithmeticNormalization
