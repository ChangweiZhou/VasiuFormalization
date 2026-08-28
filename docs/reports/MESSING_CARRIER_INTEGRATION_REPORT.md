# Messing carrier integration report — round M-CRYS 5C

Scope: `RequestProject/Crystalline/**`, `RequestProject/Audit/**`, `scripts/**`.
No file owned by the AE.3 / reductive / Shimura / Hodge-cover line was touched.
No Kisin, no Grothendieck–Messing deformation, no formal-smoothness integration.

## Status table

| Issue | Before archive 35 | After this round |
|---|---|---|
| vector group | arbitrary `Vec : CommGroupSchemeOver S → Prop` | intrinsic `VasiuICM.IsVectorGroupLocally` (finite **locally free**); no class parameter anywhere on the source path |
| exact extension | categorical `Epi` | fppf: `Flat` + `Surjective` + `LocallyOfFinitePresentation` on `proj`, plus the categorical kernel condition in the middle (`MessingVectorExtension`) |
| Lie | arbitrary `LieAlgebraDatum` / ungated `Γ(G, O_G)` | `Va3.Lie.lieOfAffine`, gated by `[IsAffine G.carrier]`; two affineness theorems proved |
| dMessing | actual but detached | source-facing carrier `dMessing X = Lie(X.E)^∨` on the actual fppf-exact extension, with independence, functoriality, and the abelian-scheme wrapper |
| UVE finite-level tower | unaudited | audited: **DERIVABLE-BUT-UNPROVED**, quarantined in `Va3.Dieudonne.Messing.Quarantine`, off the source path |
| Hom-Witt | quarantined | quarantined (comparison target only, restated against the corrected carrier) |

## 1. Source audit — what is the universal vector extension object?

Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2 (verbatim): the crystal is obtained "by
taking the dual of the Lie algebra of the universal vector extension of the
abelian scheme `A` (or of the `p`-divisible group of `A`) (see [Me] and [Fa3])".

**A. Is `E(G)` a universal vector extension of the `p`-divisible group `G`
itself?**  Yes.  Both the source sentence and Messing's construction (LNM 264,
Ch. IV) attach the universal extension to the object itself — the abelian
scheme `A`, or the Barsotti–Tate group `G` — as an extension
`0 → V(G) → E(G) → G → 0` by a vector group, whose `Lie` is the crystal.  The
source object is therefore indexed by `A` (or `G`), not by a tower.

**B. Is it constructed as / equivalent to a compatible system of universal
extensions of the finite levels `G[p^n]`?**  Not certified here.  Universal
extensions of finite locally free group schemes are a known part of the
literature (Mazur–Messing), and a finite-level description of the crystal is
plausible, but Messing's LNM 264 and Mazur–Messing LNM 370 are **not present in
this repository** — only Vasiu's TeX source is.  I therefore record this as
*unresolved from the available sources* rather than asserting it.  What is
certain is that any such description is a **comparison theorem**, not the
definition Vasiu quotes.

**C. If finite-level extensions occur, what is the exact category and transition
direction?**  Also not certifiable from the available sources.  The previously
coded orientation (each level extension universal in the same category of vector
extensions, transitions `E(G_n) ⟶ E(G_{n+1})` covering `G_n ↪ G_{n+1}`) is a
plausible reconstruction; it is not source-certified, in particular not the
claim that the level-wise universal objects live in the *same* category of
extensions by vector groups as the `p`-divisible-group-level one.

**D. Verdict.**

```text
UVE-TOWER = DERIVABLE-BUT-UNPROVED
```

Action taken: `UniversalVectorExtensionTower` is **kept** (its abstract
mathematics is intact and still compiles) but moved into the namespace
`Va3.Dieudonne.Messing.Quarantine` in
`RequestProject/Crystalline/MessingDieudonneCrystal.lean`, together with
`LieAlgebraDatum`, `MessingDieudonneCrystalData`,
`MessingDieudonneCrystalExistsStatement` and the two Hom–Witt comparison
statements that referred to them.  Nothing on the source-facing path uses any of
them; a machine-checked dependency-closure guard enforces this.

## 2. Exactness convention

Messing's sequence `0 → V → E(G) → G → 0` is exact as a sequence of fppf
sheaves.  The convention adopted for the source-facing carrier is therefore:

```text
proj : E → A   is   Flat ∧ Surjective ∧ LocallyOfFinitePresentation
                    (AlgebraicGeometry.Flat / .Surjective /
                     .LocallyOfFinitePresentation of the pinned Mathlib)
incl : V → E   realises the categorical kernel of proj
```

packaged as `Va3.Dieudonne.Messing.IsFppfCoverMorphism` and as the three new
fields of `Va3.Dieudonne.Messing.MessingVectorExtension`, which extends the
generic `Va3.Dieudonne.VectorExtension IsVectorGroupLocally A`.  The generic
categorical notion is retained (as `CategoricalVectorExtension`) for the results
that are genuinely categorical — transport along an isomorphism, the universal
property, uniqueness — but a categorical `Epi` is never treated as fppf
exactness: no `instance`, `def` or coercion upgrades a categorical extension to
a Messing extension, and the hostile theorems
`flat_of_categorical_upgrade` / `surjective_of_categorical_upgrade` show that
any such blanket upgrade would prove flatness and surjectivity of the
projection of *every* categorical vector extension.

Proved on the exactness side: `IsFppfCoverMorphism.of_isPullback` (fppf covers
are stable under base change, from Mathlib's base-change stability of the three
properties) and `IsFppfCoverMorphism.of_finiteLocallyFree`.

## 3. Vector-group scope

Chosen: **option A** — the source-facing class is the finite locally free one.

* `MessingVectorExtension` requires `VasiuICM.IsVectorGroupLocally` of its
  kernel.
* `VasiuICM.IsVectorGroup` (globally free, `G ≅ V(O_S^n)`) is retained as the
  special case, with the proved implication
  `IsVectorGroup → IsVectorGroupLocally` and **no** converse.
* The converse over an arbitrary base is stated, unproved and unused, as
  `Va3.Dieudonne.Messing.LocallyFreeVectorGroupsAreFree`; the hostile test
  `locallyFree_upgrade_iff` records that identifying the two classes *is* that
  statement.

Nothing claims the globally free definition is the general Messing notion.  Over
Vasiu's local affine bases (`R_e`, `V_0`, `W(k)`) finite projective modules are
free, so the two classes are expected to agree there; that expectation is not
proved and is not used.

## 4. Affineness: theorem and boundary

`Va3.Lie.lieOf` is computed from the **global sections** `Γ(G, O_G)`, which are
the coordinate ring only for affine `G`.  Round 5C therefore:

* introduces the gated forms `Va3.Lie.omegaOfAffine`, `Va3.Lie.lieOfAffine`,
  which require an `[IsAffine G.carrier]` instance, and the gated functoriality
  `lieOfAffineMap`, `lieOfAffineCongr`;
* **proves** the affineness facts that are available:
  * `Va3.Lie.isAffine_affineSpaceGroup` — `V(O^n)` over `Spec R` is affine;
  * `Va3.Lie.isAffine_of_isVectorGroup` — a globally free vector group over
    `Spec R` is affine;
  * `Va3.Lie.isAffine_of_isFiniteLocallyFree` — a finite locally free group
    scheme over `Spec R` is affine;
  * `Va3.Dieudonne.Messing.isAffine_pDivisibleStage` — hence every level
    `G[p^n]` of a `p`-divisible group over `Spec R` is affine;
* **isolates** the missing theorem as
  `Va3.Dieudonne.Messing.UniversalVectorExtensionTotalSpaceAffine X`
  (`IsAffine X.E.carrier`), indexed by the actual source extension `X`.  It is
  not a docstring restriction: `dMessing` takes `[IsAffine X.E.carrier]` as an
  instance argument, so the carrier cannot be formed without it, and a guard
  fails the build if that argument disappears.

Affineness of the total space of an extension of an affine group scheme by a
vector group is *not* proved here (it needs fppf descent for affineness, which
the pinned Mathlib does not provide in this form).

## 5. The carrier

`RequestProject/Crystalline/MessingDieudonneCarrier.lean`:

* `dMessing X = Module.Dual R (lieOfAffine R X.E)` — an actual `R`-module;
* `dMessing_unique` — independence from the choice of universal extension
  (proved, via `isUniversalMessingVectorExtension_unique_iso`);
* `dMessingOfHom` — contravariant functoriality in the total space;
* `exists_hom_over_of_messing_pullbackDatum`, `dMessingMapOfPullbackDatum`,
  `dMessingMapOfPullbackDatum_spec` — functoriality along a homomorphism of the
  base groups, given the pullback datum the universal property needs;
* base change: the exactness half is proved (`IsFppfCoverMorphism.of_isPullback`);
  the extension-level base-change theorem for Messing extensions is *not*
  claimed, because the required identification of the base-changed projection
  with a pullback of the original is not formalised;
* no Frobenius, no filtration, no connection.  Vasiu's further assertions about
  `M` are recorded as typed **targets on the actual carrier**
  (`DMessingFrobeniusStatement`, `DMessingFreeFiniteStatement`), not as attached
  data.

## 6. Source-facing path after this round

```text
MessingVectorExtension A          (fppf-exact, locally free kernel, no `Vec`)
        ↓  Va3.Lie.lieOfAffine    (gated by IsAffine)
Lie(X.E)
        ↓  Module.Dual
dMessing X                        (Va3 §5.2.2 carrier)
        ↓  abelian-scheme wrapper
dMessingAbelian A X
```

`MessingDieudonneCrystal.lean` no longer contains any source-facing `Vec`,
`LieAlgebraDatum` or crystal-datum bundle; it contributes only the
abelian-scheme wrappers, the proved affineness of the `p`-divisible levels, the
existence boundary, and the quarantine.

**Exact remaining source-facing existence boundary:**

```text
Va3.Dieudonne.Messing.MessingCarrierExistsStatement A
  = ∃ X : MessingVectorExtension A,
      IsUniversalMessingVectorExtension X ∧ UniversalVectorExtensionTotalSpaceAffine X
```

(and its abelian-scheme form
`AbelianSchemeMessingCarrierExistsStatement`).  That is: existence of Messing's
universal vector extension, plus affineness of its total space.  Everything
downstream of such an `X` — `Lie`, the dual, independence, functoriality — is
constructed.

## 7. Hom–Witt

`RequestProject/Crystalline/MessingHomWittComparison.lean` remains an unproved
reconciliation target and is consumed by nothing.  It was updated so that its
Messing side is the corrected carrier: the extension is now a
`MessingVectorExtension (G.stage 1)` with `[IsAffine X.E.carrier]` and
`IsUniversalMessingVectorExtension`.  The dependency-closure guard fails the
build if any source-facing declaration comes to depend on the candidate module.

## 8. Guards added

`RequestProject/Audit/MessingCarrierSourceFidelityGuards.lean`:

* type-level guards that the source-facing objects have the intended shape (no
  class parameter, locally free kernel, fppf projection, affineness-gated
  carrier, module structure, isolated affineness boundary);
* an environment check that the types of `lieOfAffine`, `omegaOfAffine` and
  `dMessing` still mention `IsAffine`, that the fppf fields still mention
  `Flat` / `Surjective` / `LocallyOfFinitePresentation`, and that the extension
  still mentions `IsVectorGroupLocally`;
* an environment check that `MessingVectorExtension` has acquired no
  `Prop`-valued parameter (i.e. no `Vec` is back);
* a transitive project-internal **dependency-closure** check: the source-facing
  declarations must not depend on `LieAlgebraDatum`,
  `UniversalVectorExtensionTower`, `MessingDieudonneCrystalData`, or the
  `Hom`-into-Witt candidate modules.

Both environment checks were verified to *bite*: injecting a false needle and a
reachable forbidden name each fails the build with the intended message.

`scripts/check_messing_carrier_fidelity.sh` adds the textual counterparts (no
quarantined identifier in the carrier files, fppf fields present, no `instance`
producing a `MessingVectorExtension`, affineness restriction present, no
Hom–Witt mention, no locally-free ⇒ free claim).

`RequestProject/Audit/DieudonneSourceFidelityGuards.lean` and
`RequestProject/Scratch/DieudonneCrystalAxiomAudit.lean` were retargeted at the
quarantined names, so the round-4A guards keep running.

## 9. Verdicts

```text
UVE-TOWER                                        DERIVABLE-BUT-UNPROVED (quarantined)
EXACTNESS CONVENTION                             fppf: Flat + Surjective + LocallyOfFinitePresentation
                                                 (+ categorical kernel in the middle)
VECTOR-GROUP SCOPE                               finite locally free (IsVectorGroupLocally);
                                                 globally free is a proved special case only
AFFINENESS                                       proved for vector groups and for finite locally free
                                                 group schemes over an affine base;
                                                 total space of the universal extension = isolated
                                                 boundary, required as an instance argument
REMAINING SOURCE-FACING EXISTENCE BOUNDARY       MessingCarrierExistsStatement A
```

```text
ACTUAL D_MESSING CARRIER SOURCE-CERTIFIED: YES
```

with the explicit scope: what is certified is the **carrier** of Va3 §5.2.2 —
the chain *actual fppf-exact universal vector extension → actual affine Lie →
dual* — built from intrinsic objects with no arbitrary class, no arbitrary Lie
datum and no unstated affineness.  Existence of the extension remains external,
and no Frobenius, filtration, connection or crystal evaluation is claimed.

```text
SAFE TO START UNIVERSAL-VECTOR-EXTENSION EXISTENCE ROUND: YES
```

the target of that round being exactly
`Va3.Dieudonne.Messing.MessingCarrierExistsStatement`.
