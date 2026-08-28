# Intrinsic universal vector extension boundary; dual-abelian quarantine

**Round M-CRYS 6B — 17 August 2026.**
This round supersedes the final "smallest remaining theorem" claim of
`ABELIAN_UNIVERSAL_VECTOR_EXTENSION_REPORT.md` (round 6A).
Mazur–Messing representability was **not** attacked.

New / rewritten Lean material:

* `RequestProject/Crystalline/AbelianUniversalVectorExtension.lean` — rewritten:
  the source-facing layer, now intrinsic in `A`;
* `RequestProject/Crystalline/DualAbelianQuarantine.lean` — new: the quarantined
  candidate dual datum and the comparison-only duality target;
* `RequestProject/Audit/AbelianUVEGuards.lean` — updated (retained
  no-affineness / no-`Hom`-into-Witt / no-UVE-tower guards; the two round-6A
  guards that *demanded* the dual datum are retracted);
* `RequestProject/Audit/AbelianUVEIntrinsicGuards.lean` — new: the 6B guards;
* `RequestProject/Audit/AbelianUVEHostileTest.lean` — new: the hostile test;
* `scripts/check_abelian_uve.sh` — retargeted textual guards.

Focused builds of all five modules succeed.  They are free of `sorry`, `admit`,
`axiom`, `@[implemented_by]` and `native_decide`, and `#print axioms` on
`universalVectorExtension`, `dMessingAbelianUVE_unique`,
`dMessingAbelianUVE_baseChange`, `intrinsicDualLieSequence_of_abelianUVE`,
`Quarantine.dualAbelianSchemeCandidateExists` and
`Quarantine.hodgeSequence_of_dualComparison` returns only `propext`,
`Classical.choice`, `Quot.sound`.

---

## Required before/after table

| item | 6A | 6B |
|---|---|---|
| `E(A)` existence | depends on `D` | **intrinsic** — `AbelianSchemeUniversalVectorExtensionExists A`, definitionally `AbelianSchemeMessingCarrierExistsStatement A` |
| `D_Messing(A)` | depends on `D` | **intrinsic** — `dMessingAbelianUVE A h = Lie(E(A))^∨` |
| universal kernel | called `ω_{A^∨}` | **intrinsic `ker(E)`** — `universalVectorKernel A h`, `universalVectorKernelModule A h = Lie(ker E(A))` |
| dual abelian scheme | under-determined datum on the source path | **quarantined** as `Quarantine.DualAbelianSchemeCandidateDatum`; genuine duality only in the comparison target |
| Hodge sequence | uses candidate dual: `0 → ω_A → D_Messing(A) → Lie(A^∨) → 0` | **intrinsic** `0 → Lie(A)^∨ → D_Messing(A) → Lie(ker E(A))^∨ → 0`, **plus** a separate comparison theorem producing the `Lie(A^∨)` form from a duality premise |
| base change | depends on `D, D'` | **intrinsic** — indexed by `A, h` and `A_{R'}, h'` only |

---

## 1. Source-facing existence is intrinsic (round §1)

```lean
def AbelianSchemeUniversalVectorExtensionExists (A : AbelianSchemeCore (Spec R)) : Prop :=
  AbelianSchemeMessingCarrierExistsStatement A
```

`AbelianSchemeMessingCarrierExistsStatement A` is by definition
`MessingCarrierExistsStatement A.toCommGroupSchemeOver`, i.e.

```text
∃ X : MessingVectorExtension A.toCommGroupSchemeOver,
  IsUniversalMessingVectorExtension X .
```

No theorem was duplicated: the abelian-facing name is a definitional alias, and
`abelianSchemeUniversalVectorExtensionExists_eq` proves the equality by `rfl`
(`abelianSchemeUniversalVectorExtensionExists_iff` gives the unfolded form).

## 2. `E(A)` rebuilt without `D` (round §2)

```lean
def universalVectorExtension (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A) :
    MessingVectorExtension A.toCommGroupSchemeOver := h.choose

theorem isUniversal_universalVectorExtension …   -- proved
theorem isFppfCover_proj_universalVectorExtension …  -- proved, from the object
```

No `DualAbelianSchemeDatum`, no `HasCanonicalVectorKernel`, no arbitrary module
occurs in the construction; the guard of §10 checks the arity of
`universalVectorExtension` (exactly two explicit arguments, `A` and `h`).

## 3. `D_Messing(A)` rebuilt without `D` (round §3)

```lean
abbrev dMessingAbelianUVE (A) (h) : Type u := dMessingAbelian A (universalVectorExtension A h)
```

i.e. `Lie(E(A))^∨`.  Proved:

* an actual `R`-module structure (`inferInstance`);
* `dMessingAbelianUVE_unique` — independence of the existence proof `h`;
* `dMessingAbelianUVE_eq_of_isUniversal` — isomorphic to the carrier of *any*
  universal Messing extension of `A`.

The carrier depends on `A` and on the existence of its universal extension only.

## 4. Intrinsic universal kernel (round §4)

```lean
def   universalVectorKernel      (A) (h) : CommGroupSchemeOver (Spec R) := (universalVectorExtension A h).ker
abbrev universalVectorKernelModule (A) (h) : Type u := LieTangent R (universalVectorKernel A h)
theorem isVectorGroupLocally_universalVectorKernel …   -- proved, from the actual extension
```

The module is **not** called `ω_{A^∨}`.

## 5. Quarantine (round §5)

The round-6A datum is preserved, renamed and moved:

```lean
namespace Va3.Dieudonne.Messing.Quarantine
structure DualAbelianSchemeCandidateDatum (A : AbelianSchemeCore (Spec R)) where
  dual : AbelianSchemeCore (Spec R)
  lieRank_eq : Module.rank R (LieTangent R A.toCommGroupSchemeOver)
      = Module.rank R (LieTangent R dual.toCommGroupSchemeOver)
```

together with `candidateOmega`, `HasCandidateVectorKernel`, the retracted
existence predicate `CandidateUniversalVectorExtensionExists` and the implication
`abelianUVEExists_of_candidateVersion` (candidate ⇒ intrinsic).

No source-facing declaration mentions or depends on any of them; the
dependency-closure guard checks that *nothing* in
`Va3.Dieudonne.Messing.Quarantine` is reachable from the source-facing layer.

## 6. The true kernel comparison, separated (round §6)

The premise "`Adual` represents `Pic⁰_{A/S}` with its Poincaré biextension" is
not expressible in the pinned Mathlib (no relative Picard functor, no relative
line bundles, no quasi-coherent machinery for schemes).  The comparison is
therefore stated as a family indexed by an abstract duality predicate whose
intended meaning is exactly that, and for which the project supplies **no**
instance — the explicitly absent `IsDualAbelianScheme` supplier:

```lean
def UniversalVectorKernelOmegaDualComparison
    (isDual : AbelianSchemeCore (Spec R) → AbelianSchemeCore (Spec R) → Prop)
    (A) (h) : Prop :=
  ∀ Adual, isDual A Adual →
    Nonempty (universalVectorKernelModule A h ≃ₗ[R] omegaTangent R Adual.toCommGroupSchemeOver)
```

It is comparison-only: the guards check that it is not in the dependency closure
of `universalVectorExtension` or `universalVectorKernel`.

Why the quarantined notion may not be substituted for `isDual` is a **proved**
theorem, `candidateRelation_forces_selfDual`: for the candidate relation
(equality of Lie ranks) the family would force `Lie(ker E(A)) ≅ ω_A`, since a
scheme is candidate-dual to itself.

## 7. The Hodge sequence, repaired (round §7)

**Direction, read off the formalised Lie-exactness statement, not from memory.**
`LieOfExtensionExactStatement X` asserts exactness of

```text
0 → Lie(ker E) → Lie(E) → Lie(A) → 0 ,
```

so dualising reverses the arrows and puts `Lie(A)^∨` first:

```lean
theorem intrinsicDualLieSequence_of_abelianUVE (A) (h)
    [Module.Projective R (LieTangent R A.toCommGroupSchemeOver)]
    (hX : LieOfExtensionExactStatement (universalVectorExtension A h)) :
    ∃ inj : ω_A →ₗ[R] D_Messing(A), ∃ pr : D_Messing(A) →ₗ[R] (Lie (ker E(A)))^∨,
      Injective inj ∧ Exact inj pr ∧ Surjective pr        -- proved
```

i.e.

```text
0 ⟶ Lie(A)^∨ ⟶ D_Messing(A) ⟶ Lie(ker E(A))^∨ ⟶ 0 .
```

The identification of the terminal term with `Lie(A^∨)` is the separate
comparison theorem `Quarantine.hodgeSequence_of_dualComparison` (proved), which
takes the duality premise `isDual A Adual`, the comparison target of §6, and
reflexivity of `Lie(Adual)`, and yields

```text
0 ⟶ ω_A ⟶ D_Messing(A) ⟶ Lie(A^∨) ⟶ 0 .
```

The general dualisation lemmas `dualMap_surjective_of_exact` and
`exact_dualMap_of_exact` are unchanged and remain proved.

## 8. Base change (round §8)

```lean
def UniversalVectorExtensionBaseChangeStatement (phi) (A) (h) (h') : Prop :=
  Nonempty (GroupSchemeIsoOver ((universalVectorExtension A h).E.baseChange (Spec.map phi))
                               (universalVectorExtension (A.baseChange (Spec.map phi)) h').E)
```

— no `D, D'`.  From it, the round-5D Lie base-change statement and finite
freeness of `Lie(E(A))`, `dMessingAbelianUVE_baseChange` is reproved (**proved**):

```text
R' ⊗_R D_Messing(A)  ≃ₗ[R']  D_Messing(A_{R'}) .
```

## 9. Hostile test (round §9)

Three Lean-level facts (two constructions and one theorem), all elaborated and
free of `sorry`, show that the quarantined datum carries no duality information
at all:

* `Quarantine.selfCandidateDatum A` — every abelian scheme is a candidate dual of
  itself (`rfl` on the rank clause);
* `Quarantine.candidateDatum_of_lieRank_eq A B hrank` — *any* same-rank abelian
  scheme `B`, related to `A` in no other way, is a candidate dual of `A`; two
  unrelated same-rank candidates are therefore always available;
* consequently `Quarantine.dualAbelianSchemeCandidateExists` is provable for
  every `A`, so the candidate-existence statement is vacuous.

`RequestProject/Audit/AbelianUVEHostileTest.lean` rebuilds the retracted round-6A
architecture as explicitly hostile declarations (an existence statement indexed
by a candidate datum and pinning its `ω`; a "universal extension" carrying the
datum as an argument) and checks that all three guard mechanisms — the textual
dual-datum check, the arity check and the dependency-closure check — actually
fire on them.  The module fails the build if any guard is weakened.

## 10. Guards (round §10)

`RequestProject/Audit/AbelianUVEIntrinsicGuards.lean` fails the build if:

* any source-facing declaration (existence, `E(A)`, universality, kernel, kernel
  module, vector-group property, carrier, carrier uniqueness, base-change
  statement, base-change theorem, intrinsic dual Lie sequence) mentions
  `DualAbelianSchemeDatum`, `DualAbelianSchemeCandidateDatum`,
  `HasCanonicalVectorKernel`, `HasCandidateVectorKernel`,
  `canonicalVectorKernelModule` or `candidateOmega`;
* any of them depends on a declaration in `Va3.Dieudonne.Messing.Quarantine`;
* `universalVectorExtension` takes anything other than exactly two explicit
  arguments (`A`, `h`);
* the existence boundary constrains the kernel by hand, or the definitional
  identification with the intrinsic Messing boundary disappears;
* the `Lie(A^∨)`-form of the Hodge sequence loses its
  `UniversalVectorKernelOmegaDualComparison` premise, or that comparison enters
  the construction of `E(A)` or of its kernel.

`RequestProject/Audit/AbelianUVEGuards.lean` retains the earlier guards: no
`IsAffine` in the layer, no `UniversalVectorExtensionTotalSpaceAffine`, no
affine-coordinate `Lie`, no quarantined UVE tower / crystal data, no
`Hom`-into-Witt candidate in the dependency closure, and base change isolated
from existence.  Its two round-6A guards that *required* the dual datum and the
canonical-kernel clause in the existence boundary are retracted, and are
replaced by guards forbidding exactly what they demanded.

---

## Verdicts

**UVE EXISTENCE NOW INTRINSIC IN A: YES** — the source-facing statement is
`AbelianSchemeUniversalVectorExtensionExists A`, definitionally the Messing
carrier boundary for `A`, with no dual datum and no kernel clause.

**D_MESSING(A) NOW INTRINSIC IN A: YES** — `dMessingAbelianUVE A h = Lie(E(A))^∨`
depends on `A` and the existence proof only, and is independent of that proof
(`dMessingAbelianUVE_unique`).

**FAKE DUAL DATA OFF SOURCE PATH: YES** — the candidate datum is quarantined in
`Va3.Dieudonne.Messing.Quarantine`, and machine-checked textual, arity and
dependency-closure guards, exercised by a hostile test, keep it off every
source-facing declaration.

**SMALLEST REMAINING THEOREM:**

```lean
∀ {R : CommRingCat} (A : VasiuICM.AbelianSchemeCore (Spec R)),
  ∃ X : Va3.Dieudonne.Messing.MessingVectorExtension A.toCommGroupSchemeOver,
    Va3.Dieudonne.Messing.IsUniversalMessingVectorExtension X
```

(that is: `Va3.Dieudonne.Messing.AbelianSchemeUniversalVectorExtensionExists A`
for every `A` — Mazur–Messing I.1.9.  No dual datum.)

STOP.
