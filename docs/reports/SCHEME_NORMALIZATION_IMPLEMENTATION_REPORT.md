> **Historical conditional implementation report.** “Target M complete” below
> is withdrawn as a project-level claim. The normalization library is retained,
> but M1 remains open under Revision 5.

# Scheme normalization of arithmetic models — implementation report

Target M / Scheme 1: *actual normalization of arithmetic models.*
New files only; no Hodge / Preabelian / AE.3 / Shimura-datum source package was
touched.

## 0. Files added

| file | content |
|---|---|
| `RequestProject/Concrete/AffineNormalization.lean` | affine normalization `integralClosure A L`, its `Spec`, its morphism, generic fibre, localization compatibility, examples |
| `RequestProject/Conditional/SchemeNormalization.lean` | scheme-level normalization datum, universal property, affine charts, affine comparison, `IsNormalizationOfIn`, finiteness boundary |
| `RequestProject/Audit/IntegralModelGeometryGuards.lean` | scoped audit guard (no mathematics) |

No file outside this list was modified. `RequestProject/Audit/GateTests.lean`
was **not** extended in this round.

## 1. Source clause — what "normalization of `M` in …" means

Read from the primary sources, not paraphrased:

* **Va3, 6.1.2 (Theorem).** "`(G₁,X₁,H₁,v₁)` has an integral canonical model
  `𝓜₁` having the EEP and obtained by taking **the normalization of
  `𝓜_{O_(v₁)}` in the ring of fractions `𝓡` of `Sh_{H₁}(G₁,X₁)`**.  The scheme
  `𝓜₁` is a pro-étale cover of an open closed subscheme of `𝓜_{O_(v₁)}`." — and
  "if `Sh_p(G,X,H)` exists … `Sh_p(G₁,X₁,H₁)` … is the normalization of
  `Sh_p(G,X,H)` in `𝓡`".
* **Va3, 3.2.15.** "`𝓜` is the normalization of the Zariski closure of
  `Sh_H(G,X)` in `𝓜₁ O_(v)`".
* **Va3, 6.2.3 (proof).** "`E(Gᵢ,Xᵢ)_{(p)}` [is] the normalization of `ℤ_{(p)}`
  in `E(Gᵢ,Xᵢ)`" — the affine, arithmetic instance of the same operation.
* **Va3, 3.2.9 / 3.2.12 area.** "the normalization of `𝓜^{v′}/H̃₀` in the ring
  of fractions of the extension of `Sh_{H̃}(G,X)` to `L′`".
* **GST, `ST.tex` §8.2.3–§8.2.4.** "we can speak about the normalization `𝓝₁` of
  `𝓝` in (the ring of fractions of) `Sh(G_{1,ℚ},X₁)/H_{1p}`"; "`𝓝/H^{(p)}` … is
  the normalization of `𝓝/H^{(p)}` in the ring of fractions of
  `𝓝_{1,E(G_ℚ,X)}`"; "the normalization of `𝓜_{O_(v₂)}` in
  `Sh(G_{2,ℚ},X₂)/H_{2p}` is (i) a pro-étale cover of an open closed subscheme
  of `𝓜_{O_(v₂)}` and (ii) an integral canonical model of
  `(G_{2,ℚ},X₂,X₂,v₂)`"; and (§ proof of 6.2.2 in ST.tex) "`𝓝` is the
  normalization of the Zariski closure of `Sh(G_ℚ,X)/H_p` in `𝓜_{O_(v)}`.  The
  morphism `𝓝 → 𝓜_{O_(v)}` of `O_(v)`-schemes is finite, cf. [Va3, proof of
  Prop. 3.4.1]."

**Three objects, never two.**  base model `M`; a specified *generic object*
(the finite-level Shimura variety, or the spectrum of its ring of fractions,
always an extension of the ring of fractions of `M`); and the normalization of
`M` **in** that generic object.  The formalization preserves this: the generic
algebra `L` (resp. the generic scheme and the morphism `𝒢 → 𝓜`) is always an
explicit datum.  Normality of `M` itself is *not* used as a substitute
anywhere.

## 2. Mathlib API decision note

Searched pinned Mathlib (`v4.28.0`, commit `8f9d9cf…`) for scheme
normalization, integral closure, integral/finite morphisms, generic fibres and
gluing.  Findings that decided the design:

* `Mathlib/AlgebraicGeometry/Normalization.lean` **does** provide relative
  normalization (Stacks 035H) for a qcqs morphism `f : X ⟶ Y`:
  `Scheme.Hom.normalization`, `Scheme.Hom.fromNormalization` (with an
  `IsIntegralHom` instance), `Scheme.Hom.toNormalization` (dominant),
  `normalizationDesc` + `normalization.hom_ext` (universal property),
  `normalizationObjIso` (affine charts are `integralClosure` of sections),
  `IsIso f.toNormalization` for integral `f` (Stacks 03GP), inheritance of
  `IsReduced`/`IsIntegral`, and `IsIso (f.normalizationPullback g)` for smooth
  `g` (Stacks 03GV).
  **Consequence: no gluing/effectivity boundary is needed at all** — gluing is
  already effective in Mathlib, so the round exposes it rather than
  axiomatizing it, and `AffineNormalizationChart` in the sense of the brief is
  unnecessary (its content is the proved `chartIso`).
* `integralClosure`, `IsIntegralClosure`, `le_integralClosure_iff_isIntegral`,
  `integralClosure_idem`, `IsIntegrallyClosed.integralClosure_eq_bot`,
  `integralClosure.isFractionRing_of_finite_extension`,
  `integralClosure.isIntegrallyClosedOfFiniteExtension`,
  `IsLocalization.integralClosure`, `IsLocalization.Away.integralClosure`,
  `IsIntegralClosure.finite`, `AlgEquiv.mapIntegralClosure`,
  `IsIntegral.map_of_comp_eq`.
* Morphism classes: `AlgebraicGeometry.IsIntegralHom` (+ `SpecMap_iff`),
  `AlgebraicGeometry.IsFinite` (+ `SpecMap_iff`), `IsAffineHom`,
  `isAffine_of_isAffineHom`.
* **Not** in Mathlib: any statement that normalization is finite without
  hypotheses (correctly so — it is false); nothing about pro-étale covers.

## 3. Affine normalization — actual construction and proved theorems

`VasiuICM.AffineNormalization` (`RequestProject/Concrete/AffineNormalization.lean`).

Construction (definitions, not fields):

* `ringNormalizationIn A L := integralClosure A L` — the normalization of `A`
  in the *specified generic* algebra `L`;
* `specNormalizationIn A L := Spec (CommRingCat.of (ringNormalizationIn A L))`;
* `normalizationMorphism A L : specNormalizationIn A L ⟶ Spec (CommRingCat.of A)`
  `:= Spec.map (CommRingCat.ofHom (algebraMap A (ringNormalizationIn A L)))`.

Proved:

| theorem | statement |
|---|---|
| `mem_ringNormalizationIn_iff` | membership = integrality |
| `isIntegral_ringNormalizationIn` | `Algebra.IsIntegral A A^nor` |
| `ringNormalizationIn_universal` | `B ≤ A^nor ↔ Algebra.IsIntegral A B` (largest integral subalgebra of the generic algebra) |
| `ringNormalizationIn_idem` | idempotence |
| `congrGeneric` | transport along `L ≃ₐ[A] L'` |
| `congrRingEquiv` (+`_apply`) | transport along compatible ring equivalences of *both* `A` and `L` |
| `normalizationMorphism_isIntegralHom` | `ν` is an actual `IsIntegralHom` (no hypotheses) |
| `normalizationMorphism_isFinite` | `ν` is `IsFinite` given finiteness of the ring map |
| `isFractionRing_ringNormalizationIn` | generic fibre: `IsFractionRing A^nor L` for `L/K` finite |
| `fractionRingEquiv` | `Frac(A^nor) ≃ₐ L` |
| `isIntegrallyClosed_ringNormalizationIn` | the normalization is normal |
| `localizationNormalizationHom` | actual comparison map `A^nor → (S⁻¹A)^nor` |
| `isLocalization_ringNormalizationIn` | `S⁻¹(integralClosure A L) = integralClosure (S⁻¹A) (S⁻¹L)` |
| `isLocalization_away_ringNormalizationIn` | the `Away` version |

Nonvacuity: `ringNormalizationIn_int_rat` and
`ringNormalizationIn_self_of_isIntegrallyClosed` (trivial case: normalizing an
integrally closed domain inside its fraction field returns the ring);
`ringNormalizationOfIntegers` (for a number field `K`, the normalization of `ℤ`
in `K` is the ring of integers — the operation of Va3 6.2.3 on reflex fields);
`one_zero_mem_ringNormalizationIn_prodRat` /
`ringNormalizationIn_prodRat_ne_bot` (a genuinely nontrivial case: the generic
object is disconnected, as finite-level Shimura varieties are, and the
normalization is strictly larger than the base).

## 4. Generic-fibre recovery

Proved in the shape the library supports: for a domain `A` with fraction field
`K` and a **finite** extension `L/K`, `IsFractionRing (integralClosure A L) L`
and `FractionRing (A^nor) ≃ₐ L`.  The three objects `A`, `K = Frac A` and `L`
are kept distinct in the statement, so "normalization in `K`" and
"normalization in a finite extension `L/K`" are never conflated; the arithmetic
localization enters only through §5.

## 5. Localization compatibility

`isLocalization_ringNormalizationIn` is proved with the actual comparison
homomorphism constructed here (`localizationNormalizationHom`, built by
restricting `algebraMap S Sf` and using `IsIntegral.map_of_comp_eq` /
`IsIntegral.tower_top`) together with the two scalar towers, so the statement
needs **no** external algebra instance as a hypothesis.  This is exactly the
`O_E → O_(v)` compatibility: normalizing over the localized arithmetic base
gives the localization of the normalization.

## 6. Scheme-level normalization

`VasiuICM.SchemeNormalization` (`RequestProject/Conditional/SchemeNormalization.lean`).

`SchemeNormalizationData S` carries only `model`, `modelToBase`, `generic`,
`genericToModel` (qcqs).  Everything else is a **definition**:
`normalization := genericToModel.normalization`,
`nu := genericToModel.fromNormalization`,
`toNormalization`, `structureMorphism := nu ≫ modelToBase`.

Proved: `toNormalization_nu` (factorization `𝒢 → 𝓝 → 𝓜`), `nu_isIntegralHom`,
`nu_isAffineHom`, `toNormalization_isDominant`, reduced/integral inheritance,
`isIso_toNormalization` for an already integral generic morphism, the universal
property `desc` / `toNormalization_desc` / `desc_comp` and the uniqueness
`desc_unique` **as an actual equality of scheme morphisms**, the affine chart
comparison `chartIso` (sections over an affine open = the affine normalization
of §3), and `normalization_smoothBaseChange` (normalization commutes with
smooth base change — the `W(k)`-base-change clause of ST.tex).

Affine comparison (the bridge between §3 and §6), all proved:

* `affineGlobalSectionsIso : Γ(𝓝, ⊤) ≅ CommRingCat.of (integralClosure A L)`;
* `affineGlobalSectionsIso_nu`: under it, `ν` is the inclusion `A → A^nor`;
* `affineNormalizationIso : (affineData A L).normalization ≅ specNormalizationIn A L`;
* `affineNormalizationIso_hom_normalizationMorphism`:
  `iso.hom ≫ normalizationMorphism A L = ν`.

## 7. The replacement for `ModelGeometryBoundary.IsNormalizationOfIn`

`IsNormalizationOfIn g ν : Prop` is now an actual **definition**:
`∃ e : N ≅ g.normalization, e.hom ≫ g.fromNormalization = ν`, indexed by the
actual generic morphism `g` and the actual candidate morphism `ν`.  Proved:
`isNormalizationOfIn_self`, `IsNormalizationOfIn.isIntegralHom`,
`IsNormalizationOfIn.unique`, `IsNormalizationOfIn.exists_lift`, and
`isNormalizationOfIn_normalizationMorphism` (the affine construction satisfies
it).  Restrictiveness is witnessed by
`not_isIntegral_algebraMap_int_rat` and
`not_isNormalizationOfIn_specRatToSpecInt` (the actual morphism
`Spec ℚ ⟶ Spec ℤ` is not a normalization of `Spec ℤ` in anything).

**What Job C will later be able to delete** from
`RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean` (not
edited in this round):

* the field
  `ModelGeometryBoundary.IsNormalizationOfIn : {X Y : Scheme} → (X ⟶ Y) → … → Prop`
  can be deleted outright.  Every use of `B.IsNormalizationOfIn f …` can be
  replaced by `VasiuICM.SchemeNormalization.IsNormalizationOfIn g f`, where `g`
  is the actual morphism from the finite-level Shimura variety (or the spectrum
  of its ring of fractions) to the model — the datum the source itself
  supplies.  In particular the toy interpretation `IsNormalizationOfIn := IsIso`
  of `RepresentedPreabelianTransferModel.geometryBoundary` can be dropped: with
  the definition above, `IsNormalizationOfIn g g.fromNormalization` is a
  theorem, not an interpretation choice, and the anti-vacuity theorem
  `geometryBoundary_isNormalizationOfIn_not_trivial` is subsumed by
  `not_isNormalizationOfIn_specRatToSpecInt`.
* the *integrality* half of "the morphism `𝓝 → 𝓜_{O_(v)}` is finite" no longer
  needs to be assumed anywhere: it is `SchemeNormalizationData.nu_isIntegralHom`.

Job C was **not** edited this round; this is a migration note only.

## 8. Finiteness — the single remaining boundary

Normalization is **not** finite over an arbitrary noetherian base.  Va3 obtains
finiteness from the arithmetic setting ("the morphism `𝓝 → 𝓜_{O_(v)}` of
`O_(v)`-schemes is finite, cf. [Va3, proof of Prop. 3.4.1]", using finite type
over the Dedekind/arithmetic base `O_(v)` and finiteness of the relevant
generic extension); pinned Mathlib has no theorem covering that generality.

The clause is therefore isolated as exactly one statement, **indexed by the
actual morphism**:

```lean
structure FiniteNormalizationTheorem (D : SchemeNormalizationData S) : Prop where
  nu_isFinite : IsFinite D.nu
```

No detached `IsFiniteNormalization : Prop` was introduced.  Two theorems show
the boundary is honest and reachable:
`finiteNormalizationTheorem_affine` (it holds as soon as the ring extension is
finite) and `finiteNormalizationTheorem_numberField` (it holds for the ring of
integers of a number field — the situation of Va3 6.2.3), proved from
`IsIntegralClosure.finite`.

## 9. Exact Mathlib APIs used

`integralClosure`, `le_integralClosure_iff_isIntegral`, `integralClosure_idem`,
`integralClosure.isIntegral`, `IsIntegrallyClosed.integralClosure_eq_bot`,
`integralClosure.isFractionRing_of_finite_extension`,
`integralClosure.isIntegrallyClosedOfFiniteExtension`, `FractionRing.algEquiv`,
`IsLocalization.integralClosure`, `IsLocalization.Away.integralClosure`,
`IsIntegral.map_of_comp_eq`, `IsIntegral.tower_top`, `RingHom.restrict`,
`RingEquiv.ofRingHom`, `AlgEquiv.mapIntegralClosure`,
`IsIntegralClosure.finite`, `RingHom.finite_algebraMap`,
`AlgebraicGeometry.Spec`, `Spec.map`, `Scheme.ΓSpecIso`,
`Scheme.ΓSpecIso_naturality`, `SpecMap_ΓSpecIso_hom`, `Scheme.isoSpec`,
`Scheme.toSpecΓ_naturality`, `AlgebraicGeometry.ext_of_isAffine`,
`isAffine_of_isAffineHom`, `IsIntegralHom` (+`SpecMap_iff`), `IsFinite`
(+`SpecMap_iff`), `Scheme.Hom.normalization`, `Scheme.Hom.fromNormalization`,
`Scheme.Hom.toNormalization`, `Scheme.Hom.normalizationObjIso`,
`Scheme.Hom.fromNormalization_app`, `Scheme.Hom.normalizationDesc`,
`Scheme.Hom.normalization.hom_ext`, `Scheme.Hom.normalizationPullback`.

## 10. Verification performed

* `lake env lean RequestProject/Concrete/AffineNormalization.lean` — clean;
* `lake env lean RequestProject/Conditional/SchemeNormalization.lean` — clean;
* `lake build RequestProject.Concrete.AffineNormalization`,
  `lake build RequestProject.Conditional.SchemeNormalization`,
  `lake build RequestProject.Audit.IntegralModelGeometryGuards` — all succeed
  (the guard prints its confirmation);
* `git diff --check` — clean;
* forbidden-construct scan on the three new files: no `sorry`, no `admit`, no
  `axiom`, no `implemented_by`, no `native_decide`;
* `#print axioms` on the load-bearing theorems: only `propext`,
  `Classical.choice`, `Quot.sound`.

No full `lake build`, no `GateReport`, no `scripts/run_semantic_gates.sh` was
run: no shared foundation was modified.

## 11. Status

* H = closed.
* Target M / scheme-normalization: **complete**, with one explicitly indexed
  theorem boundary (finiteness of `ν`), which is a genuine mathematical
  hypothesis rather than a formalization gap; global gluing needed **no**
  boundary, since pinned Mathlib's relative normalization is already effective.
