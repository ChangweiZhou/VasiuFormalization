# Round M-CRYS 6M — `Γ(A, O_A) = K` over a field base: the constancy input becomes a theorem

**Files.**

* `RequestProject/Crystalline/AbelianConstancyProperFieldBase.lean` (mathematics)
* `RequestProject/Audit/AbelianConstancyProperFieldBaseGuards.lean` (hostile-audit
  guards)

**Informal sources.** Mazur–Messing, *Universal extensions and one dimensional
crystalline cohomology*, LNM 370, Ch. I (`Hom(A, V) = 0` opens the exact sequence
of the universal extension); Messing, *The crystals associated to Barsotti–Tate
groups*, LNM 264, Ch. I; Mumford, *Abelian Varieties*, §II.4 (`Γ(A, O_A) = K` for
an abelian variety over a field, whence every morphism into an affine `K`-scheme
is constant).

## 1. What was open

Round 6I proved the implications

```text
IsIso (A.hom.appTop)      ⟹  ProperConstancyIntoVectorGroups A   (affine base)
StructureSheafConstancy A ⟹  ProperConstancyIntoVectorGroups A   (arbitrary base)
```

but the geometric input itself — the elementary avatar of `f_*O_A = O_S` — was a
named hypothesis, because the pinned Mathlib has no direct images of
quasi-coherent sheaves and hence no cohomology-and-base-change theorem.

## 2. What this round proves

Over a **field** base the input is a theorem, and properness is the only
geometric hypothesis used.

| Theorem | Statement |
|---|---|
| `AlgebraicGeometry.Scheme.isIso_appTop_of_section_of_isField` | `f : X ⟶ Z` with a section and `Γ(X, O_X)` a field (and `Γ(Z, O_Z)` nonzero) induces an isomorphism on global sections |
| `AlgebraicGeometry.Scheme.isIso_appTop_of_universallyClosed_of_section` | `Γ(X, O_X) = K` for `X` integral, universally closed over `Spec K`, with a `K`-rational point |
| `VasiuICM.CommGroupSchemeOver.isIso_appTop_of_universallyClosed` | the same for a group scheme, the rational point being the identity section |
| `Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_universallyClosed` | constancy into finite locally free vector groups over a field base |
| `Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_universallyClosed` | `Hom(A, V) = 0` over a field base |
| `Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree_of_universallyClosed` | Messing's universal property from representability alone |
| `Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representability_over_field` | existence of the universal vector extension from the representability boundary alone |
| `Va3.Dieudonne.Messing.structureSheafConstancy_of_universallyClosed` | the general-base formulation `f_*O_A = O_S` of round 6I, over a field base (`Spec K` has only the opens `⊥` and `⊤`) |
| `VasiuICM.AbelianSchemeCore.properConstancyIntoVectorGroups_over_field`, `…abelianToLocallyFreeVectorGroupHomZero_over_field` | the same for the project's abelian-scheme carrier |
| `Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule_over_field` | over a field base the relative-`H¹` datum alone yields `E(A)` |

### The argument

1. `Γ(A, O_A)` is a **field**: `A` is integral and universally closed over
   `Spec K`, so Mathlib's `AlgebraicGeometry.isField_of_universallyClosed`
   applies.  (No finite-type hypothesis is used; the field is not claimed to be
   finite over `K`.)
2. The identity section `A.one : Spec K ⟶ A` gives
   `A.hom.appTop ≫ A.one.appTop = 𝟙`.
3. `A.one.appTop` is a ring homomorphism out of a **field** into a nonzero ring,
   hence injective; an injective map with a right inverse is a two-sided
   inverse, so `A.hom.appTop` is an isomorphism.
4. Round 6I's affine-base theorem then gives constancy, and its group-theoretic
   endgame gives `Hom(A, V) = 0`.

No algebraic closedness, no finite type, no coherent cohomology.  In particular
the hypotheses hold for an abelian variety over an arbitrary field.

## 3. Honest scope

* The hypotheses are **integrality of the total space** and **universal
  closedness of the structure morphism**, both carried explicitly.  Mathlib
  cannot yet derive integrality from smoothness plus geometric connectedness of
  the fibres, so it is not deduced from `AbelianSchemeCore`.
* The base is `Spec K` for a field `K`.  Over a general base the round-6I
  hypothesis `StructureSheafConstancy A` (i.e. `f_*O_A = O_S`) is untouched: it
  needs cohomology and base change, which the pinned Mathlib cannot state.
* The representability boundary (`MazurMessingRepresentabilityTheoremLocallyFree'`
  / the relative-`H¹` datum), the general non-split effectivity input and Stacks
  02VM are not affected by this round.

## 4. Verification

* `lake build` of both new modules: clean, no warnings.
* No `sorry`, `admit`, `axiom`, `unsafe`, `native_decide` or
  `@[implemented_by]`; `python3 scripts/check_source_hygiene.py` passes.
* The guard module checks, against the elaborated environment, that the
  statement of the field-base constancy theorem mentions neither
  `StructureSheafConstancy` nor any global-sections hypothesis; that the cone
  does not depend on the blanket rigidity, the false global-freeness statement,
  the dual-abelian quarantine or `StructureSheafConstancy`; that the proofs
  really go through `AlgebraicGeometry.isField_of_universallyClosed` and the
  round-6I affine-base core; that the non-vacuity witnesses exist; and that every
  headline theorem uses only `propext`, `Classical.choice`, `Quot.sound`.
