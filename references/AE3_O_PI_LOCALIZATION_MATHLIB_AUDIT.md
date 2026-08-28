# Pinned-Mathlib audit for the `O` / `π`-localization / `R₀` / `R` base chain

Round: Prompt 1 of the "Vasiu–Moonen next round after the source-exact R₀/R
audit" series.  **Audit only — no Lean declaration in `RequestProject/` was
added, removed, retyped or migrated in this round.**

Toolchain actually used for every probe below:

```text
lean-toolchain : leanprover/lean4:v4.28.0
mathlib rev    : v4.28.0  (lake-manifest.json)
```

Every signature quoted in this document was obtained by executing the probe in
the pinned environment; `EXISTS` means the constant elaborated, `ABSENT` means
the probe reported `Unknown constant`/`Unknown identifier`, and
`DERIVABLE (probe passed)` means a complete proof term/definition was
elaborated in this round.  Nothing here is quoted from memory.

--------------------------------------------------------------------------

## 0. Executive table

| Notion needed by Vasiu §4.3.4–§4.3.7 | Pinned Mathlib status | Selected API |
|---|---|---|
| `O` a DVR | EXISTS | `IsDiscreteValuationRing O` |
| `π` a uniformizer of `O` | EXISTS, *not* as a separate definition | `Irreducible π`, equivalently `IsLocalRing.maximalIdeal O = Ideal.span {π}` |
| `K = Frac(O)` | EXISTS | `[Field K] [Algebra O K] [IsFractionRing O K]` |
| `B[1/π]` for an `O`-algebra `B` | EXISTS | `Localization.Away (algebraMap O B π)` / predicate `IsLocalization.Away (algebraMap O B π) S` |
| canonical maps between `π`-localizations | EXISTS | `IsLocalization.map` (+ `IsLocalization.map_comp` for the square) |
| algebra towers | EXISTS | `IsScalarTower`, `IsScalarTower.of_algebraMap_eq`, `IsScalarTower.algebraMap_apply` |
| base change of modules | EXISTS | `TensorProduct R₀ R M₀` with `Module.Free`/`Module.Finite` instances |
| base change of affine groups | project-local, EXISTS | `AffineGroupHopf.baseChange` (`RequestProject/Concrete/AffineGroupBaseChange.lean`) |
| quotient rings `R/I`, `R/(I+J)` | EXISTS (project already wraps them) | `Ideal.Quotient.mk`, project `componentBase`/`overlapBase` |
| nilradical + its nilpotence | EXISTS | `nilradical`, `IsNoetherianRing.isNilpotent_nilradical` |
| faithfully flat `O → R` | EXISTS | `Module.FaithfullyFlat O R` (⇒ `FaithfulSMul` ⇒ injective `algebraMap`) |
| **strict henselization** | **ABSENT** | no `StrictHenselian*`, no `strictHenselization` anywhere in pinned Mathlib; only `HenselianLocalRing` + `IsSepClosed (ResidueField ·)` + `IsLocalHom` |
| reductive group scheme, Zariski closure of a subgroup, `GL(M)` as an affine group | ABSENT (Mathlib **and** project) | Target-O external boundary |

--------------------------------------------------------------------------

## 1. Layer `O`: DVR and uniformizer

### 1.1 `IsDiscreteValuationRing`

```text
IsDiscreteValuationRing : (R : Type u_1) → [inst : CommRing R] → [IsDomain R] → Prop
    -- Mathlib/RingTheory/DiscreteValuationRing/Basic.lean          EXISTS
IsDiscreteValuationRing.exists_irreducible :
  ∀ (R : Type u_1) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R], ∃ ϖ, Irreducible ϖ
                                                                         EXISTS
IsDiscreteValuationRing.addVal :
  (R : Type u_1) → [CommRing R] → [IsDomain R] → [IsDiscreteValuationRing R] → AddValuation R ℕ∞
                                                                         EXISTS
IsDiscreteValuationRing.TFAE                                             EXISTS
```

Note the class carries `[IsDomain R]` and (through the class definition)
`IsLocalRing`, `IsPrincipalIdealRing`; so `IsDiscreteValuationRing O` is the
full source hypothesis "`O` is a discrete valuation ring", not a fragment.

### 1.2 Uniformizer — the decisive point

Mathlib's DVR file states explicitly (`DiscreteValuationRing/Basic.lean`, lines
41–42):

```text
It's a theorem that an element of a DVR is a uniformizer if and only if it's
irreducible.  We do not hence define `Uniformizer` at all, because we can use
`Irreducible` instead.
```

and provides

```text
IsDiscreteValuationRing.irreducible_iff_uniformizer (ϖ : R) :
    Irreducible ϖ ↔ IsLocalRing.maximalIdeal R = Ideal.span {ϖ}          EXISTS
Irreducible.maximalIdeal_eq {ϖ : R} (h : Irreducible ϖ) : …              EXISTS
IsDiscreteValuationRing.associated_of_irreducible                        EXISTS
```

Probe result: `IsDiscreteValuationRing.Uniformizer` is **ABSENT**
(`Unknown constant`).

There *is* a second, valuation-theoretic notion in the pinned tree:

```text
Valuation.IsUniformizer (v : Valuation A Γ) [v.IsRankOneDiscrete] (π : A) : Prop
    := v π = hv.generator
    -- Mathlib/RingTheory/Valuation/Discrete/Basic.lean:157             EXISTS
Valuation.Uniformizer (bundled structure)                                EXISTS
Valuation.IsUniformizer.is_generator, Valuation.associated_of_isUniformizer, …
```

but it is indexed by a chosen rank-one-discrete valuation, i.e. it would force
the project to carry a valuation datum that Vasiu §4.3.4 does not mention.

**Selected**: `(π : O)` together with `Irreducible π` (equivalently
`IsLocalRing.maximalIdeal O = Ideal.span {π}` via
`irreducible_iff_uniformizer`).  This is a Mathlib notion, is *not* a
caller-selected `Prop` field, is exactly equivalent to "generator of the maximal
ideal", and is precisely what the source's "let `π` be a uniformizer of it"
means.  In particular `π ≠ 0` and `π` is a non-unit are consequences, not extra
data.

### 1.3 `K = Frac(O)`

Standard: `[Field K] [Algebra O K] [IsFractionRing O K]`, `IsFractionRing.injective`.
`Frac(O)` is *only* used by the source in §4.3.4 to define the symplectic space
`(W, ψ)`; it is **not** the base of any group in §4.3.6(3).  See §5 of the
architecture selection document.

--------------------------------------------------------------------------

## 2. `π`-localization

### 2.1 Constructions and predicates

```text
@Localization.Away : {M : Type u_1} → [CommMonoid M] → M → Type u_1        EXISTS
@IsLocalization.Away :
  {R : Type u_1} → [CommSemiring R] → R → (S : Type u_2) → [CommSemiring S] → [Algebra R S] → Prop
                                                                            EXISTS
@Localization.awayMap :
  (f : R →+* P) → (r : R) → Localization.Away r →+* Localization.Away (f r)  EXISTS
@Localization.awayLift : (f : R →+* P) → (r : R) → IsUnit (f r) → Localization.Away r →+* P
                                                                            EXISTS
@IsLocalization.Away.map (S) {P} (Q) (f : R →+* P) (r : R)
    [IsLocalization.Away r S] [IsLocalization.Away (f r) Q] : S →+* Q        EXISTS
@IsLocalization.map (Q) (g : R →+* P) (hy : M ≤ Submonoid.comap g T) : S →+* Q
                                                                            EXISTS
@IsLocalization.map_comp (hy) :
  (IsLocalization.map Q g hy).comp (algebraMap R S) = (algebraMap P Q).comp g EXISTS
@IsLocalization.lift (∀ y ∈ M, IsUnit (g y)) : S →+* P                       EXISTS
```

`IsLocalization.Away.awayMap` and `IsLocalization.Away.map_eq` are **ABSENT**.

### 2.2 Why `IsLocalization.Away.map` alone is not enough

Probe (failed, recorded verbatim):

```lean
noncomputable example : PiLoc O π R₀ →+* PiLoc O π R :=
  IsLocalization.Away.map _ _ (algebraMap R₀ R) (algebraMap O R₀ π)
-- failed to synthesize instance of type class
--   IsLocalization.Away ((algebraMap R₀ R) ((algebraMap O R₀) π)) (PiLoc O π R)
```

The reason is that the source's `R[1/π]` inverts `algebraMap O R π`, while
`IsLocalization.Away.map` demands an instance for the *syntactically different*
element `algebraMap R₀ R (algebraMap O R₀ π)`.  The two agree only up to
`IsScalarTower.algebraMap_apply`, which is a propositional equality, so the
instance is not found.  Using `IsLocalization.map` with the submonoid
inclusion side-condition avoids the mismatch and keeps `R[1/π]` literally
"invert the image of the *source* uniformizer".

### 2.3 The selected spine (probe passed, complete)

```lean
abbrev PiLoc (O : Type u) [CommRing O] (π : O) (B : Type u) [CommRing B] [Algebra O B] : Type u :=
  Localization.Away (algebraMap O B π)

noncomputable def piLocMap : PiLoc O π R₀ →+* PiLoc O π R :=
  IsLocalization.map (M := Submonoid.powers (algebraMap O R₀ π))
    (T := Submonoid.powers (algebraMap O R π)) _ (algebraMap R₀ R)
    (by rintro x ⟨n, rfl⟩; exact ⟨n, by simp [← IsScalarTower.algebraMap_apply]⟩)

theorem piLocMap_comp :
    (piLocMap π).comp (algebraMap R₀ (PiLoc O π R₀))
      = (algebraMap R (PiLoc O π R)).comp (algebraMap R₀ R) :=
  IsLocalization.map_comp _

noncomputable instance : Algebra (PiLoc O π R₀) (PiLoc O π R) := (piLocMap π).toAlgebra

noncomputable example : IsScalarTower R₀ (PiLoc O π R₀) (PiLoc O π R) :=
  IsScalarTower.of_algebraMap_eq (fun x => by
    show algebraMap R₀ (PiLoc O π R) x = (piLocMap π).comp (algebraMap R₀ (PiLoc O π R₀)) x
    rw [piLocMap_comp]
    simp [IsScalarTower.algebraMap_apply R₀ R (PiLoc O π R)])
```

`DERIVABLE (probe passed)`: all five declarations elaborated with no errors and
no `sorry`, under the hypotheses
`[CommRing O] [CommRing R₀] [CommRing R] [Algebra O R₀] [Algebra O R] [Algebra R₀ R] [IsScalarTower O R₀ R]`.
Note that **no** domain, local, noetherian or reduced hypothesis is needed for
the spine; those are source hypotheses used elsewhere, not by the localization.

Consequences relevant to the architecture:

* the commuting square `R₀ → R → R[1/π]` = `R₀ → R₀[1/π] → R[1/π]` is a
  theorem (`IsLocalization.map_comp`), never a field;
* the `Algebra (R₀[1/π]) (R[1/π])` instance is *constructed* from that map, so
  `AffineGroupHopf.baseChange` along it is available (§4 below);
* universes are unproblematic: `Localization.Away (r : B)` lives in the same
  universe as `B`.

### 2.4 Component `π`-localization (probe passed)

```lean
example : Algebra O (R ⧸ I) := inferInstance          -- EXISTS
example : IsScalarTower O R (R ⧸ I) := inferInstance  -- EXISTS

noncomputable def compMap : PiLoc O π R →+* PiLoc O π (R ⧸ I) :=
  IsLocalization.map (M := Submonoid.powers (algebraMap O R π))
    (T := Submonoid.powers (algebraMap O (R ⧸ I) π)) _ (Ideal.Quotient.mk I)
    (by rintro x ⟨n, rfl⟩
        exact ⟨n, by simp only [map_pow]; congr 1; rw [IsScalarTower.algebraMap_apply O R (R ⧸ I)]⟩)
```

`DERIVABLE (probe passed)`.  So `(R/I_i)[1/π]` and the canonical
`R[1/π] → (R/I_i)[1/π]` are constructions, not data; the same recipe gives
`(R/(I_i+I_j))[1/π]`.

### 2.5 Ring-theoretic properties transported to `B[1/π]`

```lean
example [IsNoetherianRing A] (r : A) : IsNoetherianRing (Localization.Away r) := inferInstance -- EXISTS
example [IsReduced A]        (r : A) : IsReduced       (Localization.Away r) := inferInstance -- EXISTS
```

Both found by instance search.  `IsLocalRing (B[1/π])` is of course **false** in
general and must not be assumed; likewise `B[1/π]` is not a field unless `B` is
a DVR-like ring — this is exactly the collapse the architecture must prevent.

--------------------------------------------------------------------------

## 3. Quotients, nilradical, reducedness

```text
Ideal.Quotient.mk, Ideal.Quotient.algebra, IsScalarTower O R (R ⧸ I)         EXISTS
example [IsNoetherianRing A] (I : Ideal A) : IsNoetherianRing (A ⧸ I) := inferInstance
                                                                             EXISTS
nilradical : (R : Type u_1) → [CommSemiring R] → Ideal R                     EXISTS
IsNoetherianRing.isNilpotent_nilradical :
  ∀ (R) [CommSemiring R] [IsNoetherianRing R], IsNilpotent (nilradical R)     EXISTS
Ideal.isRadical_iff_quotient_reduced (I : Ideal R) : I.IsRadical ↔ IsReduced (R ⧸ I)
                                                                             EXISTS
```

* `IsReduced (A ⧸ nilradical A)` is **not** an instance (probe: instance search
  and `exact?` both fail) but is `DERIVABLE (probe passed)`:

```lean
example (A : Type) [CommRing A] : (nilradical A).IsRadical := by
  have : nilradical A = (⊥ : Ideal A).radical := rfl
  rw [this]; exact Ideal.radical_isRadical _
```

combined with `Ideal.isRadical_iff_quotient_reduced`.

* Therefore Prompt 7's `N^n = 0` on `R₁₂ = R/(I₁+I₂)` need **not** be a
  caller-supplied ideal-plus-exponent pair: `R₁₂` is noetherian as a quotient of
  the noetherian `R`, and `IsNoetherianRing.isNilpotent_nilradical` gives
  `IsNilpotent (nilradical R₁₂)`, i.e. exactly `∃ n, N ^ n = 0`.
  The present field pair `nilradical : Ideal R`, `nilradical_nilpotent` in
  `VasiuAE3ActualSourceData` is thus both *wrong-ring* and *redundant*.

The project's own quotient layer (`RequestProject/Conditional/AE3QuotientBase.lean`)
already provides, and must be reused rather than reimplemented:

```text
IsCodimensionZeroComponentIdeal, ComponentIdealFamily,
componentBase / componentQuotient / componentQuotientAlgHom,
overlapIdeal / overlapBase / overlapQuotient / componentToOverlapLeft/Right,
tripleOverlapIdeal / tripleOverlapBase / overlapToTriple*,
plus the k[x,y]-style anti-collapse example (`exampleFamily`, `antiCollapse_summary`).
```

--------------------------------------------------------------------------

## 4. Base change

### 4.1 Modules (Mathlib)

```lean
example [CommRing R₀] [CommRing R] [Algebra R₀ R] [AddCommGroup M₀] [Module R₀ M₀]
    [Module.Free R₀ M₀] [Module.Finite R₀ M₀] :
    Module.Free R (TensorProduct R₀ R M₀) ∧ Module.Finite R (TensorProduct R₀ R M₀) :=
  ⟨inferInstance, inferInstance⟩            -- EXISTS (both by instance search)
```

so the source equation `M = M₀ ⊗_{R₀} R` can be an actual definition with the
freeness/finiteness of `M` *derived*, not assumed.  `Algebra.TensorProduct.rightAlgebra`
EXISTS for the algebra-side variant.

### 4.2 Affine groups (project-local; there is no Mathlib affine group scheme)

`RequestProject/Concrete/AffineGroupBaseChange.lean`:

```text
AffineGroupHopf.baseChange (G : AffineGroupHopf.{u, v} R) (S : Type u₂) [CommRing S] [Algebra R S]
    : AffineGroupHopf.{u₂, max u₂ v} S
AffineGroupHopf.baseChange_Coord, toBaseChange, counit_toBaseChange, antipode_toBaseChange
AffineGroupHopf.Hom.baseChange, id_baseChange, comp_baseChange
ClosedSubgroup.baseChange, baseChange_ideal, mem_baseChange_points_iff
HopfIdeal.baseChange, baseChange_toIdeal
pointsBaseChangeEquiv (+ naturality)
AffineGroupHopf.genericFibre [IsDomain R] (K) [Field K] [Algebra R K] [IsFractionRing R K]
AffineGroupHopf.toGenericFibre  (same hypotheses)
```

Two facts decide the architecture:

1. `baseChange` needs **only** `[Algebra R S]`.  Since §2.3 constructs
   `Algebra (R₀[1/π]) (R[1/π])`, the source identity
   `H' = pullback of H₀'` can be a *definition* `H' := H₀'.baseChange (R[1/π])`,
   not an independently chosen group plus an equality.
2. `genericFibre` is the *only* place where `[IsDomain R]` + `IsFractionRing`
   enter.  It is `baseChange` to a fraction field, i.e. a special case, and it
   is what the current public package uses as its "generic fibre".  That is the
   §4.3.7(3) mechanism, not the §4.3.6(3) `R[1/π]` fibre.

`GL(M)` as an `AffineGroupHopf` is **ABSENT** from the project (search over
`RequestProject/` finds only `Matrix.GeneralLinearGroup`-valued *point* families,
never a coordinate Hopf algebra of `GL_n`).  This is a real Target-O gap that
Prompt 5 must confront honestly.

--------------------------------------------------------------------------

## 5. Strict henselization and faithful flatness

### 5.1 Strict henselization — ABSENT

A full-tree search of the pinned Mathlib for
`StrictHenselian|strictHenselization|StrictlyHenselian` returns **no match**.
What exists is:

```text
HenselianLocalRing (class)                                                EXISTS
IsSepClosed (IsLocalRing.ResidueField R)                                  EXISTS
IsLocalHom (f : R →+* S)                                                  EXISTS
```

which is precisely the triple the current
`VasiuAE3ActualSourceData` already carries (`henselianR`,
`residueField_sepClosed`, `strictHenselization_isLocalHom`).  Mathlib has no
construction `R₀ ↦ R₀^{sh}` and no universal property, so:

* the *object* `R` and the *map* `R₀ → R` must stay data;
* the *consequences* consumed by the source proof must be spelled out as
  Mathlib notions (local hom, henselian, separably closed residue field,
  injective, faithfully flat / ind-étale as far as source-used);
* a caller-selectable predicate named `IsStrictHenselization` is forbidden by
  the round's own governance and would in any case be semantically empty.

Status: **Target-O external construction boundary**, with the exact
provenance disclosure carried on the structure.

### 5.2 Faithful flatness — EXISTS

```text
Module.FaithfullyFlat (R) (M) [CommRing R] [AddCommGroup M] [Module R M] : Prop   EXISTS
Module.FaithfullyFlat.iff_flat_and_lTensor_faithful                               EXISTS
Module.FaithfullyFlat.of_linearEquiv                                              EXISTS
example [Module.FaithfullyFlat O R] : Function.Injective (algebraMap O R) :=
  FaithfulSMul.algebraMap_injective O R                                           EXISTS
```

So the source's "`R` is a **faithfully flat** `O`-algebra" is expressible as
`Module.FaithfullyFlat O R`, and it *implies* the injectivity of `O → R`; the
latter must therefore not be a separate field.

What is **absent** is any faithfully-flat *descent of group-theoretic
properties* (smoothness, reductivity, closed immersion).  Prompt 8's "descent of
the `R`-result back to `R₀`" therefore remains an external boundary and must be
indexed by the actual maps, not asserted.

--------------------------------------------------------------------------

## 6. Notions Mathlib does not have at all (unchanged from earlier rounds)

```text
reductive group scheme;             Zariski closure of a subgroup scheme;
GL(M) as an affine group scheme;    amalgamated sum of group schemes;
SGA3 big-cell / uniqueness theorems; split reductive group over a base;
AUT^ss of a Lie algebra;            strict henselization.
```

Each stays a named, object-indexed external interface (Target O).  The point of
Prompts 2–8 is not to remove these boundaries but to make sure the objects they
are indexed by sit over the **source-exact base rings**.

--------------------------------------------------------------------------

## 7. Probe log (what was actually executed this round)

1. `#check` batch: `IsDiscreteValuationRing`, `…exists_irreducible`, `…addVal`,
   `…Uniformizer` (ABSENT), `Localization.Away`, `IsLocalization.Away`,
   `IsLocalization.Away.map`, `IsLocalization.lift`, `Module.FaithfullyFlat`,
   `IsStrictHenselianLocalRing` (ABSENT).
2. grep of `Mathlib/RingTheory` for uniformizer notions → DVR file comment +
   `Valuation.IsUniformizer`.
3. full-tree grep for `StrictHenselian|strictHenselization|StrictlyHenselian` →
   no match.
4. `IsLocalization.Away.map` instance-mismatch probe → failure recorded in §2.2.
5. `piLocMap` / `piLocMap_comp` / `Algebra` instance / `IsScalarTower` probe →
   passed (§2.3).
6. quotient `π`-localization probe → passed (§2.4).
7. `IsNoetherianRing`/`IsReduced` transport probes → passed (§2.5).
8. nilradical probes: `IsNoetherianRing.isNilpotent_nilradical` EXISTS;
   `IsReduced (A ⧸ nilradical A)` not an instance, derived (§3).
9. module base-change free/finite probe → passed (§4.1).
10. faithfully-flat injectivity probe → `FaithfulSMul.algebraMap_injective`.

No file under `RequestProject/` was modified.
