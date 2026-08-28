# Finite arithmetic normalization — Target M / Scheme 8

Files added this round (all build cleanly, no `sorry`, no new axioms):

* `RequestProject/Concrete/ArithmeticNormalizationFinite.lean` — the ring layer;
* `RequestProject/Conditional/ArithmeticSchemeNormalizationFinite.lean` — the scheme layer
  (chart bridge, local-to-global, arithmetic instantiations, base change);
* `RequestProject/Audit/ArithmeticNormalizationFiniteGuards.lean` — regression guards.

One documentation change was made to `RequestProject/Conditional/SchemeNormalization.lean`
(the docstring of `FiniteNormalizationTheorem`); no statement there was altered.

---

## 0. The exact source clauses

Vasiu asserts finiteness of a normalization in exactly one place in the relevant argument,
the proof of Prop. 3.4.1 (`Va3_src/Va3_2003.tex`):

> "As `𝒮ᵢ` is an excellent scheme (it is of finite type over `O_(v)`), we get that `𝒫ᵢ` is
> finite over `𝒮ᵢ`, and so of finite type over `O_(v)`."

with, in the lines immediately above,

> "As the morphism `𝓜/Hᵢ → 𝓜₁/Kᵢ` is integral, we deduce that `𝒫ᵢ` is integral over the
> Zariski closure `𝒮ᵢ` of `𝒫_{iE}` in `𝓜_{1E}/Kᵢ` and has the same generic fibre as `𝒮ᵢ`."

GST `ST.tex` §8.2.3 quotes this as "The morphism `𝓝 → 𝓜_{O_(v)}` of `O_(v)`-schemes is finite,
cf. [Va3, proof of Prop. 3.4.1]".

The hypotheses actually available in the source are therefore:

| Source hypothesis | Where |
| --- | --- |
| base is `O_(v)`, a localization of the ring of integers `O_E` of a number field at a prime — a DVR of mixed characteristic, fraction field of characteristic `0` | Va3 3.2.9, 6.2.3 |
| `𝒮ᵢ` is of **finite type** over `O_(v)` | Va3, proof of 3.4.1 |
| `𝒮ᵢ` is a Zariski closure of a subscheme of the generic fibre, hence **reduced/integral**, but *not* assumed normal | Va3, proof of 3.4.1 |
| the ring extension is **generically finite** ("has the same generic fibre") and integral | Va3, proof of 3.4.1 |
| **excellence** of finite-type `O_(v)`-schemes is invoked by name | Va3, proof of 3.4.1; also 5.2 ("N-1 ring", excellence) |
| the model being normalized in 6.1.2 is `𝓜_{O_(v₁)}`, a **smooth** hence **normal** `O_(v₁)`-scheme | Va3 6.1.2 |
| the generic object is the ring of fractions `𝓡` of a finite-level Shimura variety, a **finite extension** of the ring of fractions of the model, in characteristic `0` | Va3 6.1.2, 3.2.15 |

## 1. Mathlib audit

Searched in the pinned Mathlib (`v4.28.0` toolchain, Mathlib at the pinned commit):

| Searched | Result |
| --- | --- |
| `IsJapanese`, `IsNagata`, `Nagata`, `Japanese`, `Excellent` | **absent** — the only hits for these words in Mathlib are `JapaneseBracket` (analysis) and prose in `EuclideanDomain`/`NoetherNormalization`; there is no Nagata/Japanese/excellent-ring theory at all |
| `IsIntegralClosure.finite` | **present**, `Mathlib/RingTheory/DedekindDomain/IntegralClosure.lean`: `A` Noetherian integrally closed domain, `K = Frac A`, `L/K` finite separable ⟹ `Module.Finite A C` for `C` the integral closure |
| `IsIntegralClosure.isNoetherian`, `.isNoetherianRing`, `.isDedekindDomain` | present, same file |
| `RingHom.IsIntegral.to_finite` (`finite = integral + finite type`) | present |
| Noether normalization | present (`Mathlib/RingTheory/NoetherNormalization.lean`), over a **field** only |
| locality of `AlgebraicGeometry.IsFinite` | present: affine property `affineAnd RingHom.Finite`, `IsZariskiLocalAtTarget`, `HasAffineProperty.of_iSup_eq_top` |
| relative normalization of schemes, charts, smooth base change | present (`Mathlib/AlgebraicGeometry/Normalization.lean`), already consumed by Scheme 1 |

**Strongest general arithmetic theorem available: `IsIntegralClosure.finite`.**  There is no
Nagata/excellence statement to fall back on, so any case where the base chart is *not* normal
has to be reduced to a normal ring by hand.

## 2. What is proved

### Ring layer (`RequestProject/Concrete/ArithmeticNormalizationFinite.lean`)

* `moduleFinite_ringNormalizationIn_of_isIntegrallyClosed` — **the exact ring theorem that
  proves finiteness**: `A` Noetherian integrally closed domain, `K = Frac A`, `L/K` finite
  separable ⟹ `Module.Finite A (integralClosure A L)`.  It *is* Mathlib's
  `IsIntegralClosure.finite`, applied to the project's `ringNormalizationIn`.
* `moduleFinite_ringNormalizationIn_charZero` — the same with `CharZero K` in place of
  separability (separability of a finite extension of a characteristic-`0` field is automatic
  in Mathlib); this is the form matching Vasiu, whose fraction fields all contain `ℚ`.
* `restrictScalars_ringNormalizationIn` / `moduleFinite_ringNormalizationIn_of_isIntegral_base`
  — **transfer along an integral base extension**: if `A` is integral over `P` inside `L`, then
  `A^nor` and `P^nor` have the same underlying set, and `P`-finiteness gives `A`-finiteness.
  This is the formal counterpart of Vasiu's step "`𝒫ᵢ` is integral over `𝒮ᵢ`", and it needs
  **no** normality, Noetherianity or finite-type hypothesis on `A`.
* Case A `moduleFinite_ringNormalizationIn_dedekind` — arithmetic Dedekind/DVR base with
  characteristic-`0` fraction field.
* Case A′ `moduleFinite_ringNormalizationIn_localization` — the **localization `O_(v)`**:
  `O` Dedekind, `M ≤ O∖{0}` a multiplicative set, `O_M` the localization; proved by showing
  `O_M` is again Dedekind with the same fraction field (`IsLocalization.isDedekindDomain`,
  `IsFractionRing.isFractionRing_of_isLocalization`).
* Case B `moduleFinite_ringNormalizationIn_of_isIntegral_dedekind` — any algebra **integral**
  (in particular module-finite) over such a base; no normality assumed.
* Case C `moduleFinite_ringNormalizationIn_polynomial`, C′
  `moduleFinite_ringNormalizationIn_localization_normal` — the relative affine line `O[X]` over
  an arithmetic base, and localizations of arbitrary normal Noetherian arithmetic rings: the
  finite-type cases which are **normal**.
* `finite_algebraMap_ringNormalizationIn` — the `RingHom.Finite` form.

### Scheme layer (`RequestProject/Conditional/ArithmeticSchemeNormalizationFinite.lean`)

* `isFinite_of_iSup_eq_top` — **the actual local-to-global passage**.  For an affine morphism
  `f` and an affine open cover `U i` of the target with `(f.app (U i)).hom.Finite`, `f` is
  `AlgebraicGeometry.IsFinite`.  Proved with Mathlib's locality of `IsFinite`
  (`HasAffineProperty.of_iSup_eq_top` for `affineAnd RingHom.Finite`).  **No second
  scheme-level finiteness boundary is left.**
* `nu_app_finite_of_moduleFinite` — the **chart bridge**: over an affine open `U` of the model,
  `ν.app U` is Mathlib's `algebraMap Γ(𝓜,U) (integralClosure Γ(𝓜,U) Γ(𝒢, g⁻¹U))` composed with
  an isomorphism (`Scheme.Hom.fromNormalization_app`), so module-finiteness of the affine
  normalization on the chart gives finiteness of the chart ring map.
* `nu_isFinite_of_charts`, `finiteNormalizationTheorem_of_charts` — the two combined: an affine
  cover of the model with module-finite affine normalizations **proves** the source clause
  `FiniteNormalizationTheorem D` for the actual constructed `ν`.
* Arithmetic instantiations, all unconditional:
  `finiteNormalizationTheorem_dedekind` (case A), `finiteNormalizationTheorem_localization` and
  `finiteNormalizationTheorem_numberField_localization` (case A′, the `O_E → O_(v)` passage),
  `finiteNormalizationTheorem_of_isIntegral_dedekind` (case B),
  `finiteNormalizationTheorem_normal` (normal Noetherian charts, i.e. the charts of Vasiu's
  smooth models), `finiteNormalizationTheorem_polynomial` (a finite-type arithmetic example).
* `finiteNormalizationTheorem_baseChange` — **base-change compatibility**, consuming Scheme 5:
  along a smooth (in particular étale) arithmetic base change, where the Scheme-5 comparison
  morphism is an isomorphism, finiteness of `ν` transports to the base-changed datum, using
  Mathlib's stability of `IsFinite` under base change.

## 3. The five questions

**What exact ring theorem proves finiteness?**
Mathlib's `IsIntegralClosure.finite`: for a Noetherian integrally closed domain `A` with
fraction field `K` and a finite separable extension `L/K`, the integral closure of `A` in `L`
is a finite `A`-module.  Everything else proved here is a reduction to it: the characteristic-0
specialisation (separability automatic), the transfer along integral base extensions, and the
localization/polynomial stability of "Noetherian + integrally closed".

**Which Vasiu hypotheses match it?**
The base `O_(v)` (Dedekind/DVR, characteristic-`0` fraction field) matches exactly; so do the
charts of the *smooth* models `𝓜_{O_(v)}` of 6.1.2 (normal Noetherian), the generically finite
extension "same generic fibre" (finite extension of fraction fields), and the characteristic-`0`
generic fibre (separability).  The integrality of `𝒫ᵢ` over `𝒮ᵢ` matches the transfer theorem.
What does **not** match is Vasiu's use of excellence for the *reduced but not normal*
finite-type `O_(v)`-scheme `𝒮ᵢ` in the proof of 3.4.1.

**Is the proof fully general for Vasiu's applications?**
No, and the gap is sharp.  Covered: `O_(v)` itself; every algebra integral over an arithmetic
Dedekind base (case B, e.g. finite covers); every **normal** Noetherian chart, including
finite-type ones such as smooth models, `O[X]`, and localizations thereof (cases C, C′); and
every model admitting an affine cover with these properties, via the local-to-global theorem.
Not covered: a chart which is of finite type over `O_(v)` and only **reduced** — precisely
Vasiu's `𝒮ᵢ`.  That case needs the Nagata (N-2) property of finite-type `ℤ_{(p)}`-algebras.

**Is any Nagata/excellence theorem still external?**
Yes, exactly one: *finite-type algebras over `ℤ_{(p)}` (or over any excellent/Nagata base) are
Nagata, i.e. their normalization in a finite extension of the total fraction ring is
module-finite even without normality.*  Pinned Mathlib has no Nagata/Japanese/excellent-ring
theory whatsoever, so this is not "postponed API plumbing" but genuinely missing mathematics.
It is **not** postulated anywhere in this project: no axiom, no `sorry`, no boundary structure
was added for it.  The consequence is only that the reduced-non-normal finite-type case is not
among the proved instantiations.  (Note also that in the equicharacteristic-`0` situation this
external theorem could be replaced by Noether normalization over a field, which Mathlib does
have; that route does not apply to Vasiu's mixed-characteristic `𝒮ᵢ` and was therefore not
pursued.)

**Can `FiniteNormalizationTheorem` be removed from the Vasiu path?**
From the *arithmetic* path, yes, and it has been: every arithmetic statement above produces a
`FiniteNormalizationTheorem` as an actual theorem, so nothing on that path needs to assume it.
It is deliberately **kept** in the generic library
(`RequestProject/Conditional/SchemeNormalization.lean`), because `SchemeNormalizationData`
permits arbitrary bases for which finiteness is false; its docstring now records that the
arithmetic pathway proves it.  This is the architecture requested in §7 of the task:

* generic normalization library — finiteness optional, stated as one clause indexed by the
  actual `ν`;
* Vasiu arithmetic normalization — finiteness proved.

## 4. Examples and restrictiveness

The previously proved example (`finiteNormalizationTheorem_numberField`: the ring of integers
of a number field over `ℤ`) is untouched.  Added: the `O_(v)` example
(`finiteNormalizationTheorem_numberField_localization`) and a finite-type arithmetic example
(`finiteNormalizationTheorem_polynomial`, the relative affine line over an arithmetic Dedekind
base).  No pathological non-Nagata example was constructed; the restrictiveness witnesses
already in Scheme 1 (`not_isNormalizationOfIn_specRatToSpecInt`,
`ringNormalizationIn_prodRat_ne_bot`) remain the guards against vacuity.

## 5. Audit

Focused builds only:

```
lake build RequestProject.Concrete.ArithmeticNormalizationFinite
lake build RequestProject.Conditional.ArithmeticSchemeNormalizationFinite
lake build RequestProject.Audit.IntegralModelGeometryGuards
lake build RequestProject.Audit.ArithmeticNormalizationFiniteGuards
```

all succeed with no errors and no warnings.  `#print axioms` on the principal theorems reports
only `propext`, `Classical.choice`, `Quot.sound` (checked mechanically inside the new guard
module).  No whole-project build was run.
