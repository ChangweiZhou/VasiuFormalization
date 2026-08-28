# AE.3 Hopf-representability pilot — report

Module: `RequestProject/Conditional/AE3AffineGroupHopfPilot.lean`
Audit: `AE3_HOPF_REPRESENTABILITY_MIGRATION_AUDIT.md`
Foundation: `RequestProject/Concrete/AffineGroupHopf.lean`,
`RequestProject/Concrete/AffineGroupPoints.lean`

Status: builds with `0 errors / 0 warnings`, no `sorry`; the semantic gate
report stays at `0 violations / 113 informational findings`.

## 1. The defect being repaired

`RequestProject/Conditional/AffineAmalgamatedGroup.lean` carries, side by side,

```lean
LocalAffineGroup      : D.Index → Type uG
localGroup            : ∀ i, Group (LocalAffineGroup i)
localCoordinateRing   : D.Index → Type uA
localCoordinateRing_eq : ∀ i, localCoordinateRing i = D.Local i
```

An abstract group and a coordinate ring, with **nothing saying the ring
represents the group**: a caller may choose the trivial group together with any
coordinate algebra whatsoever. The same pattern reappears for the descended
object (`DescendedAffineGroup` / `descendedGroup` / `coordinateRing` /
`coordinateRing_eq`).

## 2. What became concrete in the pilot

`VasiuICM.AE3RepresentedAmalgamPilot` replaces the local triple by the single
field

```lean
localGroup : Index → AffineGroupHopf.{uR, uA} R
```

so a chart *is* a finite-type commutative Hopf algebra over the generic base
ring `R` (not `ℚ`; see the migration audit — the AE.3 base is a general
commutative ring, and the foundation is generic in `k`). Concretely:

| item | pilot | status |
| --- | --- | --- |
| local affine group | `AffineGroupHopf R` | actual Hopf algebra + finite type |
| overlap affine group | `AffineGroupHopf R` | actual Hopf algebra + finite type |
| restriction maps | `AffineGroupHopf.Hom (overlap i j) (local i)` | bialgebra maps, contravariant |
| group of points | `(P.localGroup i).Points A` | derived, `Group` instance proved from the Hopf axioms |
| compatible-family object | `equalizerSubalgebra : Subalgebra R (∀ i, O(Gᵢ))` | real subalgebra (the public layer builds only the subring) |
| link to the public layer | `toDiagram : FiniteAffineAmalgamDiagram` | proved; `coe_equalizerSubalgebra` shows the two equalizers have the same elements |
| counit descent | `descendedCounit`, `descendedCounit_eq` | **proved** |
| antipode descent | `antipode_mem_equalizer`, `descendedAntipode` | **proved** |
| descended group | `descendedAffineGroup : AffineGroupHopf R` | packaged, coordinate algebra *is* the equalizer |
| points of the descended group | `descendedPoints`, `descendedPointsRestrict` | derived through `equalizerEval` / `descendedEval`, constructed not assumed |
| anti-vacuity | `multiplicativeGroupPilot`, `..._equalizer_eq_top`, `..._equalizer_nontrivial` | the one-chart cover of `𝔾ₘ` is an instance; its equalizer is the whole of `k[T,T⁻¹]` |

The two descent proofs are genuine mathematics, not bookkeeping:

* **counit**: `ε_{O(Gᵢⱼ)} ∘ restrict = ε_{O(Gᵢ)}` for a bialgebra map, so on a
  compatible family all local counits agree (`counit_apply_eq`);
* **antipode**: a bialgebra map between Hopf algebras commutes with the
  antipodes (`VasiuICM.bialgHom_comp_antipode`, proved in the foundation module
  because Mathlib does not have it), and the antipode of a *commutative* Hopf
  algebra is an algebra map (`VasiuICM.AffineGroupPoints.antipode_mul`, likewise
  proved here), so `a ↦ (S(aᵢ))ᵢ` is an algebra endomorphism of the equalizer.

## 3. Representability linkage (Prompt 3 §4)

The pilot makes the abstract-group/coordinate-ring split unrepresentable:

* there is no `Group`-valued field anywhere in `AE3RepresentedAmalgamPilot`;
* `descendedAffineGroup` has `Coord := P.Equalizer` *definitionally*
  (`descendedAffineGroup_Coord` is `rfl`), so the descended coordinate algebra
  cannot be an unrelated ring;
* every group in sight is obtained as `.Points A` of an `AffineGroupHopf`;
* the restriction of points along a chart, which the public layer takes as an
  abstract `localPullback` field, is here *constructed* from the canonical
  evaluation `E →ₐ[R] O(Gᵢ)`.

A regression guard in `RequestProject/Audit/GateTests.lean` (cluster-5 block)
fails the build if any of the banned fields (`LocalAffineGroup`,
`localCoordinateRing`, `localCoordinateRing_eq`, `DescendedAffineGroup`,
`descendedGroup`, `coordinateRing`) reappears in the pilot structure, if
`localGroup` stops being valued in `AffineGroupHopf`, or if any of the descent
constructions disappears.

## 4. What remains external — the exact missing theorems

`AffineGroupHopf` was **not** weakened, and no `AffineGroupHopfLike` relaxation
was introduced. Instead the two ingredients that do not follow from the
hypotheses are the fields of an explicit input structure
`AE3RepresentedAmalgamPilot.EqualizerHopfDescent`:

1. **`hopf : HopfAlgebra R E` together with `algebra_compat`** — the descended
   comultiplication. What descends canonically from the local
   comultiplications is a map

   ```text
   E → eq( O(Gᵢ) ⊗_R O(Gᵢ) ⇉ O(Gᵢⱼ) ⊗_R O(Gᵢⱼ) ),
   ```

   and landing it in `E ⊗_R E` requires the canonical comparison map

   ```text
   E ⊗_R E → eq( O(Gᵢ) ⊗_R O(Gᵢ) ⇉ … )
   ```

   to be an isomorphism, i.e. that `- ⊗_R -` commutes with the equalizer. This
   is an exactness/flatness statement about the cover, not a formal
   consequence of the diagram. `algebra_compat` additionally records that the
   supplied Hopf structure must refine the subalgebra structure `E` already
   has — otherwise the descended counit and antipode proved above would be
   about a different algebra.

2. **`finiteType : Algebra.FiniteType R E`** — finite-type descent for the
   equalizer. Mathlib has no lemma giving finite type of an equalizer/limit of
   finite-type algebras (and none for tensor products either; see the API
   audit), and it is false without hypotheses on the cover. This is *the*
   exact missing theorem named by the Prompt 3 stop condition.

Nothing is assumed: a caller must supply genuine proofs of both.

## 5. Fields that would disappear in a full migration

From `LocalAffineGroupDescentData` / `AffineGroupDescentEffectivity`:

* `LocalAffineGroup`, `localGroup`, `localCoordinateRing`,
  `localCoordinateRing_eq` → one field `localGroup : Index → AffineGroupHopf R`;
* `DescendedAffineGroup`, `descendedGroup`, `coordinateRing`,
  `coordinateRing_eq` → `descendedAffineGroup : AffineGroupHopf R` with
  `Coord = E`;
* `localPullback` and its compatibility fields → derived from
  `descendedEval` / `Points.mapAlg`;
* any field asserting "the coordinate ring of the descended group is the
  equalizer" → `rfl`.

Two genuinely new obligations would appear in their place, and they are exactly
the two above (Hopf descent of the comultiplication; finite-type descent).

## 6. Blast radius

Zero, for now, by design:

* the public diagram `AffineAmalgamatedGroup.lean` is **unchanged**;
* `MoonenClaim592Core.lean` and `AE3GlobalReductiveClosure.lean` are
  **untouched** (not even imported);
* the pilot imports only the concrete foundation and the existing AE.3 module,
  and nothing imports the pilot except the audit modules
  (`GateTests.lean`, `GateReport.lean`, for the guard and for whole-project G5a
  scope).

A full migration would touch every consumer of `LocalAffineGroupDescentData`
and `AffineGroupDescentEffectivity`, plus the Claim 5.9.2 endpoints that
consume the descended group — which is why it is deliberately not attempted in
this round.

## 7. Verification

```text
lake build RequestProject.Conditional.AE3AffineGroupHopfPilot   → 0 errors, 0 warnings
lake build                                                      → success
bash scripts/run_semantic_gates.sh                              → gates: PASS
AUDIT/gate_report.md                                            → 0 violations, 113 findings
panic scan of AUDIT/build.log                                   → clean
rg 'sorry|admit' on the new module                              → none
```
