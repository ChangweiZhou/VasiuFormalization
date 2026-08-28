# Integral canonical models: actual extension property and actual carrier

**Target M — Scheme 3.**  New module:
`RequestProject/Conditional/IntegralCanonicalModelGeometry.lean`
(namespace `VasiuICM.ICMGeometry`).  Focused build:

```
lake build RequestProject.Conditional.IntegralCanonicalModelGeometry
```

builds cleanly with no errors and no warnings; the file contains no `sorry`/`admit`, and the
principal theorems verify with only `propext`, `Classical.choice`, `Quot.sound`.

---

## 1. Vasiu's exact definition, as read from the source

All quotations are from `Va3_src/Va3_2003.tex`.

| ingredient | exact source clause |
|---|---|
| base | [3.2.3, preamble] `O` is a DVR which is a *faithfully flat `O_(v)`-algebra*; `L = Frac(O)`, `L ⊇ E(G,X)`.  An integral canonical model is taken over `O_(v)` itself ([3.2.3 6)]), the localization of the ring of integers of the reflex field at `v \| p`. |
| integral model | [3.2.3 1)] "a faithfully flat scheme `𝓜` over `O` together with a `G(𝔸_f^p)`-continuous action and a `G(𝔸_f^p)`-equivariant isomorphism `𝓜_L ⥲ Sh_H(G,X)_L`". |
| smoothness | [3.2.3 2)] there is a compact open `H₀` such that all `𝓜/H₂ → 𝓜/H₁` are finite étale between *smooth* schemes of finite type over `O`; equivalently `𝓜` is a pro-étale cover of the smooth finite-type `O`-scheme `𝓜/H₀`. |
| generic-fibre identification | [3.2.3 1)] the isomorphism `𝓜_L ⥲ Sh_H(G,X)_L` (an isomorphism of `L`-schemes, equivariant for the prime-to-`p` Hecke action). |
| test schemes | [3.2.3 3)] *healthy regular schemes `Y` over `O`* — **not** all schemes and **not** all smooth schemes.  [3.2.1 1)–2)]: `(Y,U)` extensible means `Y` flat over `Spec ℤ`, `U ⊆ Y` open with `Y_ℚ ⊆ U` and `codim_Y(Y∖U) ≥ 2`; `Y` normal flat over `Spec ℤ` is *healthy* if for every extensible pair `(Y,U)` every abelian scheme over `U` extends to an abelian scheme over `Y`; healthy *regular* adds regularity. |
| healthy vs. formally smooth | [3.2.2 1)], proof in [3.2.17] (Faltings [Fa4]): a regular scheme formally smooth over a DVR of mixed characteristic whose residue characteristic exceeds one plus the ramification index **is** healthy. |
| extension condition | [3.2.3 3)] "every `L`-morphism `Y_L → T_L` extends … to an `O`-morphism `Y → T`". |
| uniqueness condition | [3.2.3 3)] the extension is **unique**; [3.2.3.1 7)] "a regular formally smooth scheme over `O` having the SEP is uniquely determined by its generic fibre"; [3.2.4] for `p > 2` an integral canonical model "is uniquely determined up to a unique isomorphism". |
| ICM | [3.2.3 6)] "a smooth integral model of `Sh_H(G,X)` over `O_(v)` having the EP". |
| normalization link | [3.4.1, 3.4.4] the normalization `𝓝` of the Zariski closure of `Sh(G,X)/H` in `𝓜_{O_(v)}` is a normal integral model having the (extended) extension property, and *is* an integral canonical model iff `𝓝` is formally smooth over `O_(v)`. |

The test category is **exactly** Vasiu's healthy regular schemes; it has not been replaced by
"all schemes" or by "smooth schemes".  Smooth schemes enter only through the *implication*
`smooth ⇒ healthy regular` that the source itself proves ([3.2.2 1)], [3.2.17]).

---

## 2. Constructed (actual mathematics, no external predicate)

### Generic fibre — as an actual base change
* `baseScheme O = Spec O`, `genericBase O = Spec K` with `K = Frac(O)`,
  `genericInclusion O : Spec K ⟶ Spec O`.
* `genericFibre f = pullback f (genericInclusion O)` — the actual scheme
  `M ×_{Spec O} Spec K`.  There is **no** stored `GenericFibre` field anywhere in the module.
* `genericFibreProj`, `genericFibreStruct`, `genericFibre_condition`, `genericFibre_hom_ext`.
* Functoriality, proved: `genericFibreMap` (an `O`-morphism induces a `K`-morphism),
  `genericFibreMap_proj`, `genericFibreMap_struct`, `genericFibreMap_id`,
  `genericFibreMap_comp`, `genericFibreMap_congr`, `genericFibreMap_hom_inv`,
  `genericFibreMap_inv_hom`, `genericFibreMapIso`.

### Generic-fibre identification — as an actual scheme isomorphism
* The identification is a Mathlib categorical isomorphism `e : genericFibre f ≅ X` together
  with the actual equation `e.hom ≫ xK = genericFibreStruct f` making it an isomorphism of
  `K`-schemes.  There is no `HasCorrectGenericFibre : Prop`.

### Extension property — as an actual quantification over actual test schemes
* `HasExtensionProperty T f`: for every actual `fY : Y ⟶ Spec O` in the actual test class and
  every actual `u : Y_K ⟶ M_K` satisfying the actual `K`-morphism equation
  `u ≫ genericFibreStruct f = genericFibreStruct fY`, there is a **unique** pair
  `⟨v, hv : v ≫ f = fY⟩` with the actual morphism equation `genericFibreMap v hv = u`.
  Existence, uniqueness and compatibility after generic base change are all actual equations
  of scheme morphisms.
* Derived: `HasExtensionProperty.exists_extension`,
  `HasExtensionProperty.hom_ext` (uniqueness as an equality of morphisms),
  `hasExtensionProperty_of_iso` ([3.2.3.1 5′)] for isomorphisms).

### Integral canonical model carrier
* `IsIntegralCanonicalModel T f xK e`: `Smooth f`, `Surjective f` (with
  `IsIntegralCanonicalModel.flat` deriving flatness from smoothness — the "faithfully flat"
  of [3.2.3 1)]), the generic-fibre identification equation, and the extension property.
* `IntegralCanonicalModelData`: the bundled source-facing datum — actual DVR `O`
  (`IsDiscreteValuationRing`), actual generic variety `X → Spec K`, actual model
  `M → Spec O`, actual generic-fibre isomorphism, actual `IsIntegralCanonicalModel`.  The only
  external field is the test class.
* `IsIntegralCanonicalModel.isHealthyRegular`: an ICM is itself a permitted test scheme,
  through the Faltings constraint.

### Uniqueness theorem
* `compareGenericFibres`, `compareGenericFibres_over`, `exists_icm_comparison`.
* **`icm_uniquely_isomorphic`** — [Va3, 3.2.4]: two integral canonical models of the same
  generic variety are **uniquely isomorphic over `Spec O`**, by the isomorphism inducing the
  prescribed comparison on generic fibres.  Actual category theory, derived from the extension
  property applied with the other model as test scheme.
* **`icm_iso_restricts_to_genericIso`**: the isomorphism restricts to the prescribed
  generic-fibre identification, `genericFibreMapIso Φ hΦ ≪≫ e₂ = e₁`.

### Connection to the normalization module (M-Scheme 1, consumed read-only)
* `isIntegralCanonicalModel_of_normalization` — [3.4.4]: the scheme-theoretic normalization,
  when smooth, surjective, generically identified and equipped with the EP, is an ICM.
* `hasExtensionProperty_of_isNormalizationOfIn` — anything that *is* the normalization of the
  model in the generic object (the `IsNormalizationOfIn` predicate of
  `RequestProject/Conditional/SchemeNormalization.lean`) inherits the extension property.
* `isIntegralCanonicalModel_of_isNormalizationOfIn` — the combination; with
  `icm_uniquely_isomorphic` it yields unique isomorphy of any two such normalizations.
* No file in the Shimura-datum layer was modified; in particular
  `Conditional/CorrectedPreabelianTransferSourceData.lean` (and its
  `ModelGeometryBoundary.IsIntegralCanonicalModel`) is untouched.  This module is an
  independent library, to be wired in by a later integration round.

### Nonvacuity and restrictiveness
* `hasExtensionProperty_id`, `isIntegralCanonicalModel_id`: `Spec O` really is an integral
  canonical model of `Spec K` — the extension property is *verified*, not assumed.
* `trivialICM`: an actual `IntegralCanonicalModelData` over the actual DVR `ℤ_[5]`.
* `exists_section_of_hasExtensionProperty_genericInclusion`,
  `isField_of_hasExtensionProperty_genericInclusion`,
  **`not_hasExtensionProperty_genericInclusion`**: over `ℤ_[5]` the generic fibre
  `Spec Frac(ℤ_[5])` does **not** have the extension property (a section would force `O` to be
  a field).  So `HasExtensionProperty` is not `True` in disguise.

---

## 3. Still external

1. **The healthy-regular test predicate.**  `HealthyRegularTestClass.IsHealthyRegular`
   ([Va3, 3.2.1 2)]) is the single boundary of the module.  "Healthy" is an extension property
   for *abelian schemes* across codimension-two closed subsets of the special fibre, and the
   pinned Mathlib has no abelian schemes; it is therefore carried as a predicate on the actual
   test scheme and its actual structure morphism `Y ⟶ Spec O`.  Its one constraint,
   `healthy_of_smooth`, records Faltings' theorem [Va3, 3.2.2 1), 3.2.17] in the arithmetic
   situation of the source (`O = O_(v)`, absolute ramification index one, residue
   characteristic `p ≥ 3`); it is an assumption of the datum, not a derived fact, and is
   documented as such.  `HealthyRegularTestClass.smoothTestClass` is a legitimate concrete
   instance (the smooth `O`-schemes), used for the nonvacuity/restrictiveness results.
2. **Existence for Vasiu's Shimura varieties.**  Nothing in this module asserts that the
   integral canonical model of a quadruple `(G,X,H,v)` exists (Milne's conjecture
   [Va3, 3.2.5]; Vasiu's theorems for preabelian type).  As instructed, the existence theorem
   was not attempted in this round.  What is delivered is the *property*: what it means for an
   actual scheme over an actual `Spec O` to be an integral canonical model of an actual generic
   variety, plus the uniqueness payoff.
3. **Not modelled here** (handled elsewhere in the project, or open): the
   `G(𝔸_f^p)`-continuous action and Hecke equivariance of [3.2.3 1)], the pro-étale-cover
   formulation of smoothness in [3.2.3 2)], the extended/weak/smooth/quasi/local variants
   (EEP, WEP, SEP, QEP, LEP, REP) of [3.2.3 3)–5)], and the `p = 2` uniqueness gap of [3.2.4].
