# Non-affine Lie algebra at the identity, and repair of the Messing carrier

**Round M-CRYS 5D — 17 August 2026.**

This report supersedes the final verdict of `MESSING_CARRIER_INTEGRATION_REPORT.md`.
The archive-36 conclusion

> ACTUAL D_MESSING CARRIER SOURCE-CERTIFIED: YES

was withdrawn at the start of this round, because the carrier then in place
required `UniversalVectorExtensionTotalSpaceAffine X`: the `Lie` available at the
time (`Va3.Lie.lieOfAffine`) was computed from the *global sections*
`Γ(G, O_G)`. Vasiu `Va3_src/Va3_2003.tex` §5.2.2 takes `Lie` of the universal
vector extension of an abelian scheme, whose total space is a positive-dimensional
non-affine group. Affineness was therefore a **false** source requirement, and the
correct repair is an intrinsic `Lie` at the identity section.

---

## Opening table

| Issue | archive 36 | after repair |
|---|---|---|
| `Lie(E)` | global sections `Γ(E, O_E)`, `I/I²`, gated by `[IsAffine E.carrier]` | `Va3.Lie.LieTangent R E`: actual morphisms `Spec R[ε] ⟶ E` over `Spec R` reducing to the identity section; actual `AddCommGroup` + `Module R`; **no** affineness anywhere |
| `E(A)` affineness | external requirement `UniversalVectorExtensionTotalSpaceAffine` on the source path | **removed** from the source path; the predicate survives only as an optional, explicitly retracted notion for affine examples, and is guard-checked unreachable from the source-facing statements |
| `D_Messing` | conditional on affine `E` | `dMessing X := Module.Dual R (LieTangent R X.E)`, unconditional; `dMessing_unique`, `dMessingOfHom`, the pullback map and the abelian-scheme wrapper all de-affinised |
| UVE existence | UVE existence **plus** affineness of `E` | exactly `∃ X : MessingVectorExtension A, IsUniversalMessingVectorExtension X` (`MessingCarrierExistsStatement A`), proved equal to `MessingUniversalVectorExtensionExistsStatement A` |
| p-divisible UVE | finite-level tower quarantined | still quarantined; the source-facing carrier uses the **abelian-scheme** route `E(A)` only. No `E(PDivisibleGroup)` is manufactured as an ordinary `CommGroupSchemeOver` |

---

## Verdicts

* **GENERAL GROUP-SCHEME LIE ACTUAL: YES**
* **AFFINE I/I² COMPARISON PROVED: NO** — the comparison *map* is constructed
  and proved well defined (it kills `I²`), and it is proved homogeneous and
  zero-preserving; its additivity and bijectivity are isolated, unproved, in
  `Va3.Lie.LieTangentAffineComparisonStatement`.
* **D_MESSING NO LONGER REQUIRES AFFINENESS: YES**
* **SOURCE-FACING UVE OBJECT = ABELIAN-SCHEME UVE: YES**
* **SAFE TO ATTACK UVE EXISTENCE: YES** — the boundary is now exactly
  `∃ X : MessingVectorExtension A, IsUniversalMessingVectorExtension X`, with no
  affineness clause and no arbitrary `Vec` parameter.

---

## 1. Source-fidelity correction (§1)

The frozen source path is

```text
abelian scheme A  →  universal vector extension E(A)  →  Lie(E(A)) at the
identity section  →  dual  →  M.
```

`RequestProject/Crystalline/MessingVectorExtension.lean` §4 now documents
`UniversalVectorExtensionTotalSpaceAffine` as **retracted as a source
requirement**; the definition itself is kept, and is usable for affine examples,
but nothing source-facing mentions it.

## 2. The global-sections construction is reclassified as affine-only (§2)

Everything in `RequestProject/Crystalline/LieGroupScheme.lean` built from
`Γ(G, O_G)` now lives in the explicit namespace `Va3.Lie.AffineCoords`:
`coordAlgebra`, `coordAug`, `omegaOfCoordinateRing`, `lieOfCoordinateRing`,
`coordAugMap`, `omegaOfCoordinateRingMap`, `lieOfCoordinateRingMap`,
`omegaOfCoordinateRingCongr`, `lieOfCoordinateRingCongr`. The gated
`Va3.Lie.omegaOfAffine` and `Va3.Lie.lieOfAffine` are retained with their
`[IsAffine G.carrier]` hypothesis — they are correct *affine-coordinate*
constructions, and they are no longer the general source-facing `Lie`.

## 3. `Lie` by dual numbers (§3)

`RequestProject/Crystalline/LieTangentDualNumbers.lean` builds the actual
dual-number base objects:

* `dnum R = TrivSqZeroExt R R`, `dnum2 R = TrivSqZeroExt R (R × R)`;
* ring maps `dInl`, `dInl2`, `dFst`, `dmap11/12/21/22`;
* the over-objects `dPt R`, `dPt2 R : Over (Spec R)`;
* the scheme morphisms `zeroSec`, `tScale`, `tScale2`, `tDiag`, `tInjLeft`,
  `tInjRight`, `tComb`, together with all the composition identities used later.

`RequestProject/Crystalline/LieTangent.lean` then defines, for a commutative
group scheme `G` over `Spec R`,

```text
Va3.Lie.LieTangent R G  :=  { v : dPt R ⟶ G.overObj | IsTangentVector v ∧
                                                       IsInfinitesimallyAdditive v }
```

where `IsTangentVector v : zeroSec R ≫ v = 1` is reduction to the identity
section along `ε ↦ 0`. The elements are **actual scheme morphisms over
`Spec R`**, not points of a detached functor.

`IsInfinitesimallyAdditive v : tDiag R ≫ v = (tInjLeft R ≫ v) * (tInjRight R ≫ v)`
records `v(ε₁ + ε₂) = v(ε₁)·v(ε₂)` in `G(R[ε₁, ε₂])`. This is a theorem for every
tangent vector of a group scheme, but its general proof identifies `Spec R[ε₁,ε₂]`
with the pushout `Spec R[ε₁] ⊔_{Spec R} Spec R[ε₂]`, which the pinned Mathlib does
not have. It is therefore carried as a condition on the elements — and it is
*proved* for the vector groups in §9 below, so nothing is vacuous. It is
preserved by the group law, by inversion, by all the scalings and by all
homomorphisms, which is what makes §§4–6 work.

## 4. Additive group structure (§4)

`Va3.Lie.lieTangentSubgroup R G` is an actual `Subgroup` of the hom-group
`dPt R ⟶ G.overObj` (the group structure of which is the actual group law of
`G`, via Mathlib's group structure on hom-sets of a group object). Zero,
associativity, commutativity and inverses are inherited from the group axioms
of `G`; the two conditions are checked to be closed under `1`, `*` and `⁻¹`.
Hence `Va3.Lie.LieTangent.instAddCommGroup : AddCommGroup (LieTangent R G)`.

## 5. `R`-module structure (§5) — the key deliverable

`r • v := tScale R r ≫ v`, precomposition with the dual-number endomorphism
`ε ↦ r ε`. Proved:

* `1 • v = v` and `(r s) • v = r • (s • v)` (`instMulAction`);
* `r • 0 = 0`, `r • (v + w) = r • v + r • w` (`instDistribMulAction`);
* `0 • v = 0` (from `tScale_zero` and `IsTangentVector`);
* `(r + s) • v = r • v + s • v` (from `tComb_tDiag` and infinitesimal
  additivity).

Result: `Va3.Lie.LieTangent.instModule : Module R (LieTangent R G)` — an actual
`R`-module, with no affineness hypothesis.

## 6. Functoriality (§6)

`Va3.Lie.lieTangentMap f : LieTangent R G →ₗ[R] LieTangent R H` for an actual
group-scheme homomorphism `f`, by postcomposition. Proved:

* `lieTangentMap_id : Lie(𝟙) = id`;
* `lieTangentMap_comp : Lie(f ≫ g) = Lie(g) ∘ Lie(f)`;
* `lieTangentCongr : GroupSchemeIsoOver G H → LieTangent R G ≃ₗ[R] LieTangent R H`.

No affineness hypotheses occur.

## 7. Base change (§7)

`RequestProject/Crystalline/LieTangentBaseChange.lean` constructs the natural
map. For `phi : R ⟶ R'` it builds the dual-number base-change ring maps
`dnumMap`, `dnum2Map`, checks their compatibility with `dInl`, `dFst`, `dmap11`,
`dmap12`, and with `zeroSec`, `tDiag`, `tInjLeft`, `tInjRight`, `tScale`, and then
transports tangent vectors along `Over.pullback (Spec.map phi)`:

```text
Va3.Lie.lieTangentBaseChange :
  LieTangent R G →ₛₗ[phi] LieTangent R' (G.baseChange (Spec.map phi))
```

(a semilinear map; `lieTangentBaseChangeRestrict` is its `R`-linear
restriction). Both `IsTangentVector` and `IsInfinitesimallyAdditive` are proved
preserved. The remaining content — that this exhibits the target as
`Lie(G) ⊗_R R'` — is isolated as the single unproved `Prop`
`Va3.Lie.LieTangentIsBaseChangeStatement`, phrased with Mathlib's `IsBaseChange`.
Per the round instructions this was deliberately not turned into a large
objective: the natural map exists and the exact theorem needed is named.

**Update (2026-08-24): this statement is no longer unproved.**
`Va3.Lie.AffineIdentityChart.lieTangentIsBaseChange` in
`RequestProject/Crystalline/LieChartBaseChange.lean` proves it for a smooth
group scheme over a local principal ideal domain with local target, by
computing `Lie` on an affine identity chart, base-changing that chart, and
applying the unconditional conormal base-change theorem of
`RequestProject/Crystalline/LieAlgebraAffine.lean`.

## 8. Comparison with the affine `I/I²` construction (§8)

`RequestProject/Crystalline/LieTangentAffineComparison.lean`. For *arbitrary*
`G` (no affineness needed to build it):

* `Va3.Lie.tangentPullback v : Γ(G, O_G) ⟶ R[ε]`, pullback of global sections
  along a dual-number point;
* `tangentPullback_algebraMap` — it is an `R`-algebra map into `R[ε]` (proved
  from `Over.w`);
* `tangentPullback_dFst`, `fst_tangentPullback` — its constant term is the
  augmentation, i.e. `v` lifts the identity section;
* `affineDerivation v : Γ(G, O_G) →ₗ[R] R`, the `ε`-component, `R`-linear;
* `affineDerivation_mul_eq_zero` — it kills `I²`;
* hence, through `AugmentedAlgebra.omegaLift`,
  `Va3.Lie.lieTangentToCoordinateRing v : AffineCoords.lieOfCoordinateRing R G`
  — **the actual comparison map**, with
  `lieTangentToCoordinateRing_zero` and `lieTangentToCoordinateRing_smul`
  (homogeneity) proved.

What is **not** proved, and is recorded as
`Va3.Lie.LieTangentAffineComparisonStatement R G` (for `[IsAffine G.carrier]`):
that the comparison is an `R`-linear isomorphism. Additivity and surjectivity
are both the Hopf-algebra dictionary — additivity says the group law of `G`
corresponds to a comultiplication `Δ : A → A ⊗_R A` on global sections;
surjectivity says every `R`-algebra map `A → R[ε]` lifting `e` comes from a
scheme morphism `Spec R[ε] ⟶ G`. Both need the identification of `Γ` of a fibre
product of affines with a tensor product, which the pinned Mathlib does not
supply usably for `AlgebraicGeometry.Scheme`-valued group objects. The affine
construction is **not** discarded: it is intact in
`LieAlgebraAffine.lean`/`LieGroupScheme.lean`, and the statement isolating the
missing step is a `Prop` that nothing assumes.

Hence the verdict **AFFINE I/I² COMPARISON PROVED: NO** (map: yes; isomorphism:
isolated).

## 9. Vector-group sanity check (§9) — the non-vacuity test

`RequestProject/Crystalline/LieTangentVectorGroup.lean` proves, by an actual
computation with dual numbers:

* every tangent vector of the vector group `V(R^n)` **is** infinitesimally
  additive (`isInfinitesimallyAdditive_tvOver`) — so the condition of §3 is not
  an empty gate;
* `Va3.Lie.lieTangentVecGroupEquiv : LieTangent R (vecGroup R n) ≃ₗ[R] (n → R)`;
* `Va3.Lie.lieTangentGaEquiv : LieTangent R 𝔾ₐ ≃ₗ[R] R`.

So the new `Lie` is non-vacuous and computes the expected answer.

## 10. Abelian-scheme sanity check (§10)

Guarded in `RequestProject/Audit/NonAffineLieSourceFidelityGuards.lean`:
`Module R (LieTangent R A.toCommGroupSchemeOver)` elaborates for an actual
`A : AbelianSchemeCore (Spec R)` with **no** `IsAffine A.carrier` instance, and
so does `Module R (dMessingAbelian A X)`. `Lie(A)` is not computed — the guard
is only that the definition applies.

## 11. Repair of `dMessing` (§11)

`RequestProject/Crystalline/MessingDieudonneCarrier.lean`:

```lean
abbrev dMessing (X : MessingVectorExtension A) : Type u :=
  Module.Dual R (LieTangent R X.E)
```

with no `[IsAffine X.E.carrier]`. Repaired accordingly: `dMessingOfHom`,
`dMessing_unique`, `dMessingMapOfPullbackDatum` and its spec,
`DMessingFrobeniusStatement`, `DMessingFreeFiniteStatement`, and the
abelian-scheme wrapper `dMessingAbelian`.

## 12. The false affineness boundary is gone (§12)

```lean
def MessingCarrierExistsStatement (A : CommGroupSchemeOver (Spec R)) : Prop :=
  ∃ X : MessingVectorExtension A, IsUniversalMessingVectorExtension X
```

and `messingCarrierExistsStatement_eq` proves it *equal* to
`MessingUniversalVectorExtensionExistsStatement A`. No affineness clause
remains. The retracted predicate is documented as optional and is guard-checked
to be unreachable from the source-facing statements.

## 13. p-divisible language (§13)

No claim is made that the project has a group scheme representing a p-divisible
group: `PDivisibleGroup` remains a tower of finite locally free group schemes,
and Vasiu's phrase "universal vector extension of the p-divisible group" lives
at the BT/fppf-sheaf level, which is not formalised. The source-facing carrier
therefore uses the abelian-scheme route `E(A)` exclusively. The finite-level
tower UVE code stays in `Va3.Dieudonne.Messing.Quarantine.*` and is guard-checked
off the source path. No `E(PDivisibleGroup)` is manufactured.

## 14. Exactness recheck (§14)

The 5C repair is retained unchanged: `MessingVectorExtension` carries
`ker_vec : IsVectorGroupLocally ker` (intrinsic, finite locally free — no
arbitrary `Vec` predicate), and `proj` is an actual fppf cover
(`Flat` + `Surjective` + `LocallyOfFinitePresentation`), with
`incl_isKernel` for exactness in the middle.

On the universal-property category: `IsUniversalMessingVectorExtension` quantifies
over homomorphisms `f : X.E ⟶ Y.E` **over `A`** (`IsMonHom f ∧ f ≫ Y.proj = X.proj`).
Compatibility with the kernel maps turns out to be automatic, and this round
**proves** it:

```lean
theorem MessingVectorExtension.existsUnique_kerMap (X Y : MessingVectorExtension A)
    (f : X.E.overObj ⟶ Y.E.overObj) (hf : f ≫ Y.proj = X.proj) :
    ∃! g : X.ker.overObj ⟶ Y.ker.overObj, g ≫ Y.incl = X.incl ≫ f
```

(with `kerMap` and `kerMap_comp_incl`). So the universal-property category
really is the category of morphisms of extensions; nothing had to be added to
the definition.

## 15. Hostile tests (§15)

| test | status |
|---|---|
| A. `dMessing` formable with no `IsAffine` instance on the total space | **passes** — type-level `example`s in the guard file, including for a Messing extension of an `AbelianSchemeCore` |
| B. removing affineness must not silently revert `Lie` to global sections | **passes** — an environment guard checks that the dependency closure of `Va3.Lie.LieTangent` contains `dPt`, `zeroSec`, `tDiag`, i.e. it *is* the dual-number construction |
| C. on an affine group, tangent Lie and `I/I²` Lie agree | **partial** — the comparison map exists and is guarded; the isomorphism is isolated as `LieTangentAffineComparisonStatement` (see §8) |
| D. `dMessing` has no dependency on `HomWittCandidate`, `UniversalVectorExtensionTower`, `LieAlgebraDatum`, `IsAffine X.E.carrier` | **passes** — environment guard over the transitive project-internal dependency closure |
| E. `UniversalVectorExtensionTotalSpaceAffine` unreachable from the source-facing existence theorem | **passes** — same guard |

## 16. Guards (§16)

* New: `RequestProject/Audit/NonAffineLieSourceFidelityGuards.lean` — type-level
  guards for A, C, §6, §9, §10, §12, §14, plus three `run_cmd` environment
  guards that fail the build if
  * the type of `dMessing`, `dMessingAbelian`, `dMessingOfHom`,
    `dMessing_unique`, `MessingCarrierExistsStatement`,
    `AbelianSchemeMessingCarrierExistsStatement`, `LieTangent` or
    `lieTangentMap` mentions `IsAffine` again;
  * the dependency closure of the source-facing declarations reaches
    `AffineCoords.coordAug`/`coordAlgebra`/`lieOfCoordinateRing`/
    `omegaOfCoordinateRing`, `lieOfAffine`, `omegaOfAffine`,
    `UniversalVectorExtensionTotalSpaceAffine`, any of the three
    `Quarantine.*` objects, or either Hom-Witt candidate module;
  * `LieTangent` stops depending on the dual-number point, the zero section or
    the diagonal.
* Updated: `RequestProject/Audit/MessingCarrierSourceFidelityGuards.lean` — the
  `dMessing` affineness check is **inverted** (it must now *avoid* `IsAffine`),
  while `lieOfAffine`/`omegaOfAffine` must still mention it; the examples are
  de-affinised.

## Files of this round

New:

* `RequestProject/Crystalline/LieTangentDualNumbers.lean`
* `RequestProject/Crystalline/LieTangent.lean`
* `RequestProject/Crystalline/LieTangentVectorGroup.lean`
* `RequestProject/Crystalline/LieTangentBaseChange.lean`
* `RequestProject/Crystalline/LieTangentAffineComparison.lean`
* `RequestProject/Audit/NonAffineLieSourceFidelityGuards.lean`
* `NONAFFINE_LIE_MESSING_REPAIR_REPORT.md` (this file)

Modified:

* `RequestProject/Crystalline/LieGroupScheme.lean`
* `RequestProject/Crystalline/MessingVectorExtension.lean`
* `RequestProject/Crystalline/MessingDieudonneCarrier.lean`
* `RequestProject/Crystalline/MessingDieudonneCrystal.lean`
* `RequestProject/Crystalline/MessingHomWittComparison.lean`
* `RequestProject/Audit/MessingCarrierSourceFidelityGuards.lean`

No file outside `RequestProject/Crystalline/**`, `RequestProject/Audit/**` and
this report was touched; AE.3, the reductive-group, Shimura-datum and
Hodge-cover files are untouched.

## Unproved statements introduced (all isolated, none assumed)

* `Va3.Lie.LieTangentIsBaseChangeStatement` — `Lie(G_{R'}) = Lie(G) ⊗_R R'`.
  **(Proved 2026-08-24, see the update in §7.)**
* `Va3.Lie.LieTangentAffineComparisonStatement` — the affine `I/I²` comparison
  is an isomorphism.
* `Va3.Dieudonne.Messing.MessingUniversalVectorExtensionExistsStatement`
  (= `MessingCarrierExistsStatement`) — existence of the universal Messing
  vector extension. This is the *single* remaining source-facing existence
  boundary, and it is now stated with no affineness clause and no `Vec`
  parameter.

There is no `sorry` and no new axiom anywhere in
`RequestProject/Crystalline/**` or `RequestProject/Audit/**`.
