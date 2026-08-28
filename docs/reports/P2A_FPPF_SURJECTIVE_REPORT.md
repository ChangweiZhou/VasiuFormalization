# P2A part 1 — `IsFppfSurjective` becomes a definition

Round: architecture inversion P2A, part 1.
Scope: replace the caller-supplied field

```lean
IsFppfSurjective : {G H : AffineGroupHopf.{u, v} k} → AffineGroupHopf.Hom G H → Prop
```

of `VasiuICM.RepresentedGroupBoundary` by an actual definition, prove the
stability lemmas its consumers need, and ship both a positive and a negative
witness.  `IsReductive` is untouched by this round and remains the single
surviving field of `RepresentedGroupBoundary`.

---

## 1. The definition

`RequestProject/Concrete/AffineGroupProperties.lean`:

```lean
/-- The coordinate map `O(H) → O(G)` of a morphism of affine groups, as an
`R`-algebra map. -/
def AffineGroupHopf.Hom.coordAlgHom (φ : AffineGroupHopf.Hom G H) : H.Coord →ₐ[R] G.Coord

/-- ... as a ring map. -/
def AffineGroupHopf.Hom.coordRingHom (φ : AffineGroupHopf.Hom G H) : H.Coord →+* G.Coord

/-- `φ` is an fppf epimorphism: its coordinate map is faithfully flat and of
finite presentation. -/
def AffineGroupHopf.Hom.IsFppfSurjective (φ : AffineGroupHopf.Hom G H) : Prop :=
  φ.coordRingHom.FaithfullyFlat ∧ φ.coordRingHom.FinitePresentation
```

The two conjuncts are exactly "faithfully flat" and "of finite presentation" —
the *ff* and the *fp* of fppf.  For affine group schemes over an affine base,
`Spec` of a faithfully flat ring map is surjective and is an epimorphism for the
fppf topology, so this is the correct affine-side spelling; no separate
surjectivity hypothesis has to be carried.

The predicate lives on `AffineGroupHopf.Hom`, i.e. in the same file and the same
style as the pre-existing `IsFlat` / `IsSmooth` on `AffineGroupHopf`.

### Pinned Mathlib inputs

Everything below was checked against the Mathlib revision pinned in
`lake-manifest.json` (Lean `v4.28.0`).

| Mathlib name | used for |
| --- | --- |
| `RingHom.FaithfullyFlat` | the *ff* conjunct |
| `RingHom.FinitePresentation` | the *fp* conjunct |
| `RingHom.FaithfullyFlat.of_bijective` | `IsFppfSurjective.id`, `.of_coord_bijective` |
| `RingHom.FaithfullyFlat.stableUnderComposition` | `IsFppfSurjective.comp` |
| `RingHom.FaithfullyFlat.isStableUnderBaseChange` | `IsFppfSurjective.baseChange` |
| `RingHom.FaithfullyFlat.injective` | `IsFppfSurjective.coord_injective` |
| `RingHom.FinitePresentation.id`, `.of_bijective` | `IsFppfSurjective.id`, `.of_coord_bijective` |
| `RingHom.finitePresentation_stableUnderComposition` | `IsFppfSurjective.comp` |
| `RingHom.finitePresentation_isStableUnderBaseChange` | `IsFppfSurjective.baseChange` |
| `RingHom.faithfullyFlat_algebraMap_iff`, `RingHom.finitePresentation_algebraMap` | bridging `Module.FaithfullyFlat` / `Algebra.FinitePresentation` to the `RingHom` predicates |
| `Algebra.IsPushout.comp_iff`, `Algebra.TensorProduct.rightAlgebra` | the base-change square |
| `Module.FaithfullyFlat.instOfNontrivialOfFree` | free ⟹ faithfully flat, for the `𝔾ₘ` witness |
| `AdjoinRoot.powerBasis'`, `AdjoinRoot.liftAlgHom` | `k[T,T⁻¹] = k[Tⁿ,T⁻ⁿ][X]/(Xⁿ − Tⁿ)` |
| `Algebra.FinitePresentation.quotient`, `.polynomial`, `.equiv` | finite presentation of that quotient |
| `AddMonoidAlgebra.liftNCRingHom`, `AddMonoidAlgebra.ringHom_ext`, `AddMonoidAlgebra.mapDomainBialgHom` | the Laurent-algebra manipulations |

Note the "check the exact accessor name first" instruction of the prompt: the
prompt suggested `Module.FaithfullyFlat` and `Algebra.FinitePresentation` on
`φ.coordMap`.  There is no `coordMap` accessor on `AffineGroupHopf.Hom` in this
tree — a `Hom` *is* a bialgebra map `H.Coord →ₐc[R] G.Coord`, so the round adds
the two named accessors `coordAlgHom` / `coordRingHom` (both `rfl`-transparent,
with `@[simp]` application lemmas) and states the predicate on `coordRingHom`.
The `RingHom.*` spellings, rather than the `Module.*` / `Algebra.*` ones, are
used because they are the forms that Mathlib's stability API
(`isStableUnderBaseChange`, `stableUnderComposition`) is phrased in.

---

## 2. Stability lemmas

All in `RequestProject/Concrete/AffineGroupProperties.lean`.

* `AffineGroupHopf.Hom.IsFppfSurjective.id (G) : (Hom.id G).IsFppfSurjective`
* `AffineGroupHopf.Hom.IsFppfSurjective.comp : ψ.IsFppfSurjective → φ.IsFppfSurjective → (Hom.comp ψ φ).IsFppfSurjective`
* `AffineGroupHopf.Hom.IsFppfSurjective.of_coord_bijective : Function.Bijective φ → φ.IsFppfSurjective`
* `AffineGroupHopf.Hom.IsFppfSurjective.coord_injective : φ.IsFppfSurjective → Function.Injective φ`
* `AffineGroupHopf.Hom.IsFppfSurjective.baseChange` — along the scalar extension
  of `Concrete/AffineGroupBaseChange`.

The base change lemma is factored through a standalone algebraic statement

```lean
theorem tensorBaseChangeMap_faithfullyFlat_finitePresentation …
```

which says: for a tower `R → A → B` and a scalar extension `R → S`, if `A → B`
is faithfully flat and of finite presentation then so is `S ⊗[R] A → S ⊗[R] B`.
The proof identifies the square as an `Algebra.IsPushout` (five explicit
`IsScalarTower.of_algebraMap_eq` instances are needed to make the two towers
agree definitionally) and then applies Mathlib's two `IsStableUnderBaseChange`
results.  This lemma is independently reusable and is the only nontrivial
ingredient of `IsFppfSurjective.baseChange`.

---

## 3. Witnesses

### 3.1 Positive: the `n`-th power map of `𝔾ₘ`

`AffineGroupHopf.powerMap k n : Hom (multiplicativeGroup k) (multiplicativeGroup k)`
is `AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.mulLeft (n : ℤ))`; on
coordinates it is `T ↦ Tⁿ`.

```lean
theorem multiplicativeGroup_power_isFppfSurjective
    (k : Type u) [CommRing k] [Nontrivial k] (n : ℕ) (hn : n ≠ 0) :
    (powerMap k n).IsFppfSurjective
```

and the source-facing corollary

```lean
theorem multiplicativeGroup_power_isFppfSurjective_of_isUnit
    (k : Type u) [CommRing k] [Nontrivial k] (n : ℕ) (hn : IsUnit (n : k)) :
    (powerMap k n).IsFppfSurjective
```

**The invertibility hypothesis of the prompt is not needed.**  The prompt asked
for the statement "for `n` invertible in `k`".  What the proof actually uses is
only `n ≠ 0`: the coordinate map is the inclusion of the `n`-th power subring
`k[Tⁿ, T⁻ⁿ] ⊆ k[T, T⁻¹]`, which is *free* of rank `n` as a module over the
subring (hence faithfully flat over a nontrivial base by
`Module.FaithfullyFlat.instOfNontrivialOfFree`) and finitely presented because
`k[T, T⁻¹] ≃ k[Tⁿ, T⁻ⁿ][X] / (Xⁿ − Tⁿ)`.  Invertibility of `n` is what makes
the map *étale*, which is a strictly stronger statement that this round does not
need.  Both forms are shipped so that call sites written against the prompt's
signature continue to work; the `_of_isUnit` form uses invertibility only to
rule out `n = 0`.

The supporting algebra is isolated in the new module
`RequestProject/Concrete/LaurentPowerMap.lean` (self-contained, no `sorry`),
whose main export is

```lean
theorem LaurentPowerMap.powerRingHom_faithfullyFlat_finitePresentation
    (k : Type u) [CommRing k] [Nontrivial k] (n : ℕ) (hn : n ≠ 0) :
    (powerRingHom k n).FaithfullyFlat ∧ (powerRingHom k n).FinitePresentation
```

A technical point worth recording: the source and target of `powerRingHom` are
*the same type* `LaurentPolynomial k`, so the two `Algebra k _` instances would
be identified by unification and the "subring" structure would collapse.  The
module therefore introduces an opaque type synonym `SrcCopy k n` for the source
copy, with its own algebra instance, and transports the statement across
`srcEquiv` at the end.

`IsFppfSurjective.id` is of course also a positive witness, and it is the one
the trivial models in `Conditional/` now use.

### 3.2 Negative: `μₙ ↪ 𝔾ₘ` is not an fppf epimorphism

```lean
theorem not_isFppfSurjective_mu_inclusion
    {k : Type u} [CommRing k] [Nontrivial k] (n : ℕ+) (hn : 1 < n) :
    ¬ ((mu k n).inclusion).IsFppfSurjective
```

Proof: `(mu k n).inclusion` is the quotient map
`k[T, T⁻¹] ↠ k[T, T⁻¹] / (Tⁿ − 1)`.  It kills `Tⁿ − 1`, which is nonzero in
`k[T, T⁻¹]` because `Finsupp.single n 1 ≠ Finsupp.single 0 1` over a nontrivial
`k`.  A faithfully flat ring map is injective
(`IsFppfSurjective.coord_injective`), contradiction.

The hypothesis `hn : 1 < n` is the prompt's; **the proof does not use it**, and
the round also ships the sharper

```lean
theorem not_isFppfSurjective_mu_inclusion'
    {k : Type u} [CommRing k] [Nontrivial k] (n : ℕ+) :
    ¬ ((mu k n).inclusion).IsFppfSurjective
```

valid for every `n : ℕ+`, including `n = 1`: even the inclusion of the trivial
subgroup is a closed immersion with nonzero defining ideal.  The `1 < n` form is
retained verbatim because the prompt asked for that signature; the docstring
records that the hypothesis is redundant.

`[Nontrivial k]` *is* required — over the zero ring every ring map is bijective
and the statement is false.  It is an added hypothesis relative to the prompt's
signature and is flagged here for that reason.

---

## 4. Consumers whose signatures changed

`RepresentedGroupBoundary` (in
`RequestProject/Concrete/AffineGroupMorphismProperties.lean`) lost its
`IsFppfSurjective` field.  Everything that supplied or consumed that field
changed.

| module | change |
| --- | --- |
| `Concrete/AffineGroupProperties.lean` | **new**: the definition, its five stability lemmas, `powerMap`, both witnesses |
| `Concrete/LaurentPowerMap.lean` | **new module** (positive-witness algebra) |
| `Concrete/AffineGroupMorphismProperties.lean` | field deleted; now imports `AffineGroupProperties`; `IsCentralIsogeny` / `IsCentralQuotient` re-derived on the definition, their boundary parameter is now unused (`_Φ`) and is retained only for signature stability; new `IsCentralIsogeny.isFppfSurjective`, `IsCentralQuotient.isFppfSurjective`; new `#guard_msgs` regression |
| `Conditional/DerivedCentreReductivity.lean` | `DerivedCentreGeometry extends RepresentedGroupBoundary`, so it inherited the retired field. `Γ.IsFppfSurjective π` → `π.IsFppfSurjective`; the field `quotientMapFppfSurjective` is now `quotientMap.IsFppfSurjective`; the trivial-model instance discharges it with `IsFppfSurjective.id`; the `IsFppfSurjective := fun _ => True` line of `RepresentedModel.geometry` is gone |
| `Conditional/CorrectedHodgeCoverSourceData.lean` | the two `IsFppfSurjective := fun _ => True` lines of `rationalBoundary` / `integralBoundary` are gone; new helpers `bijective_of_algebraMap_surjective`, `isFppfSurjective_unit_comp_counit`; **certificate repair**, see §5 |
| `Conditional/CorrectedPreabelianTransferSourceData.lean` | `derivedIsogeny_isCentralIsogeny` no longer discharges the fppf half by `trivial` |

No protected Moonen/Vasiu endpoint was strengthened or weakened by this round.
`IsReductive` was not touched; it remains a field, so the reductivity endpoints
are still parameterized by the caller's meaning of the word.  That is Prompt 2's
business.

### 4.1 `IsCentralIsogeny` / `IsCentralQuotient`

Both were already *definitions* built from real kernel, centrality, finiteness
and flatness conditions **plus** the external fppf half taken from the boundary
`Φ`.  With the definition in hand, the external half is internalised: the fppf
conjunct is now `φ.IsFppfSurjective`.  The `Φ` parameter itself is left in the
signature (renamed `_Φ`) so that this round does not churn the ~17 call sites;
deleting it is explicitly Prompt 3's task.

---

## 5. Stale trivial-model certificate, and its repair

Retiring the field turned up a real defect, which is recorded here in full
because it is exactly the class of failure the standing anti-vacuity rule exists
to catch.

`RepresentedHodgeCoverModel` (in `Conditional/CorrectedHodgeCoverSourceData.lean`)
is the trivial model that certifies the Hodge-cover endpoints as non-vacuous.
Its `datumBoundary` previously set

```lean
IsAbelianType := fun _ _ => True
```

so that *every* affine group over *every* base counted as being of abelian type.
Under the old regime this was harmless, because the fppf half of
`AbelianTypeRealization.derivedIsogeny` was also `True`.  Once the fppf half
became the real predicate, the obligation became: for **every** realization `R`
of an arbitrary group `G'`, the composite `unit ≫ counit` is faithfully flat and
finitely presented.  With `IsAbelianType = True` the group `G'` is completely
arbitrary and that is provably false — the certificate had become unsatisfiable,
i.e. stale.

Repair (in the same commit, not by deletion):

```lean
IsAbelianType := fun G' _ => Function.Surjective (algebraMap ℚ G'.Coord)
```

This is a legitimate narrowing of the *model's* choice, not of any endpoint:

* `IsAbelianType` is a field of the boundary structure, and the model is free to
  interpret it; the interpretation is what makes the model a model.
* `rg` confirms `IsAbelianType` is consumed nowhere else in the tree, so no
  other statement changes meaning.
* Under the narrowed interpretation, every realization's coordinate algebra is a
  quotient of `ℚ`, hence the counit is an isomorphism, hence
  `unit ≫ counit` is bijective and
  `IsFppfSurjective.of_coord_bijective` applies.  The new helper
  `isFppfSurjective_unit_comp_counit` packages this and is shared with
  `Conditional/CorrectedPreabelianTransferSourceData.lean`.

The certificate is therefore still a certificate, and it now certifies against
the real predicate rather than against `True`.

---

## 6. Regression fixture

`Concrete/AffineGroupMorphismProperties.lean` ends with

```lean
section InversionRegression

/-- error: Unknown constant `VasiuICM.RepresentedGroupBoundary.IsFppfSurjective` -/
#guard_msgs in
#check @VasiuICM.RepresentedGroupBoundary.IsFppfSurjective

end InversionRegression
```

in the style already used by `Conditional/DerivedCentreReductivity.lean`.  The
guard travels with the code: if anyone reintroduces the field, the module stops
compiling.

---

## 7. Evidence set

`scripts/run_semantic_gates.sh` gained two changes:

1. **Bug fix.** Gate G10 looked for `SEMANTIC_GATE_SPECIFICATION.md` at the
   repository root, where it does not live; the runner therefore exited `1` on
   an otherwise clean tree.  The path is now
   `docs/reports/SEMANTIC_GATE_SPECIFICATION.md`.
2. **Fail closed on the evidence set.**  A new final block requires
   `AUDIT/build.log` and `AUDIT/source_scan.txt` to exist *and* to be tracked by
   git (`git ls-files --error-unmatch`).  A gate report without a build log is a
   claim, not evidence; both files are committed with this round.

Verification performed:

```
lake build RequestProject.Concrete.AffineGroupMorphismProperties   # green
lake build                                                          # green, 8528 jobs
./scripts/run_semantic_gates.sh                                     # see AUDIT/
rg -n 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log              # no match
```

---

## 8. Follow-up items opened by this round

* **P2A part 2** — `IsReductive` is still a field, and is still the only field of
  `RepresentedGroupBoundary`.
* **P2A part 3** — the `_Φ` parameter of `IsCentralIsogeny` / `IsCentralQuotient`
  should be deleted once no consumer needs the boundary at all.
* The fppf predicate is currently affine-side only.  A scheme-side statement
  ("`Spec φ` is an fppf covering") is not needed by any present consumer and was
  deliberately not introduced.
