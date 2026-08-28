# Flat schematic-closure target — retype report

Scope: `RequestProject/Open/FlatSchematicClosureTarget.lean` and the new
supporting module `RequestProject/Concrete/GenericFibreLocalization.lean`.

Prose companion: `AE3_FLAT_SCHEMATIC_CLOSURE_TARGET.md`.
Feasibility correction still in force:
`SCHEMATIC_CLOSURE_FEASIBILITY_CORRECTION.md`.

This round rebuilt the open flat schematic-closure target around the actual
base change of affine groups constructed in the previous round.  It did **not**
prove Vasiu's flatness theorem, and it did **not** migrate the public
Claim 5.9.2 closure layer (`SchematicClosure : Set AmbientGL` is unchanged).

---

## 1. Fields removed from `GenericFibreSubgroupData`

| removed field | replacement |
| --- | --- |
| `genericCoord : Type v` | `(ambient.genericFibre K).Coord = K ⊗[R] ambient.Coord` |
| `[commRingGeneric] [hopfGeneric] [algebraRGeneric] [towerGeneric]` | instances of the base change |
| `toGeneric : ambient.Coord →ₐ[R] genericCoord` | `GenericFibreSubgroupData.toGeneric := ambient.toGenericFibre K` |
| `counit_toGeneric` | theorem `GenericFibreSubgroupData.counit_toGeneric` |
| `antipode_toGeneric` | theorem `GenericFibreSubgroupData.antipode_toGeneric` |

The datum now consists of exactly

```lean
R  K  ambient : AffineGroupHopf R  genericIdeal : HopfIdeal K (ambient.genericFibre K).Coord
```

so the generic fibre is no longer caller-supplied at all: it is the base change
`G ×_R K` of `RequestProject/Concrete/AffineGroupBaseChange.lean`, and the
canonical comparison map is the actual base-change map `a ↦ 1 ⊗ a`.

## 2. Fields removed from the theorem target

The monolithic `FlatSchematicClosureTarget` with seven fields is gone.  Of its
seven fields:

| former field | now |
| --- | --- |
| `closure_counit_stable` | theorem `counit_eq_zero_of_mem_contractedIdeal` |
| `closure_antipode_stable` | theorem `antipode_mem_contractedIdeal` |
| `closure_generic_fibre` | theorem `map_contractedIdeal_eq` |
| `closure_minimal` | theorem `eq_contractedIdeal_of_flat` (and `FlatClosureGroupData.unique_of_same_generic_fibre`) |
| `closure_comul_stable` | **still a field** (`ContractedClosureData`) |
| `closure_flat` | **still a field** (`FlatClosureGroupData`) |
| `closure_fibre_reductive` | **still a field** (`ReductiveClosureTarget`), retyped |

## 3. Facts now derived

Unconditional theorems of `GenericFibreSubgroupData` (no flatness, no coideal
input):

```text
counit_toGeneric                        ε_K(1 ⊗ a) = algebraMap R K (ε_R a)
antipode_toGeneric                      S_K(1 ⊗ a) = 1 ⊗ S_R(a)
map_contractedIdeal_le                  I·O(G_K) ⊆ J
map_contractedIdeal_eq                  I·O(G_K) = J
counit_eq_zero_of_mem_contractedIdeal   ε_R(I) = 0
antipode_mem_contractedIdeal            S_R(I) ⊆ I
smul_mem_contractedIdeal_iff            O(G_R)/I is R-torsion-free
closureQuotientMap_injective            O(G_R)/I ↪ O(G_K)/J
eq_contractedIdeal_of_flat              flat + same generic fibre ⇒ I' = I
```

Anti-vacuity: `trivialGenericFibreData`, and now also
`trivialContractedClosureData` and `trivialFlatClosureGroupData`, so the first
two open layers are inhabited requirement types rather than empty ones.

## 4. Was extension–contraction fully formalized?

**Yes.**  This is the main mathematical gain of the round, and it contradicts
the pessimistic stop condition anticipated in the round plan.

`AFFINE_GROUP_BASE_CHANGE_API_AUDIT.md` correctly reported that pinned Mathlib
has **no** packaged algebra equivalence `K ⊗[R] A ≃ₐ[R] (R⁰)⁻¹A`.  It turned
out that no such equivalence is needed: the *module-level* statement suffices,
and Mathlib does have it.

New module `RequestProject/Concrete/GenericFibreLocalization.lean`:

| name | statement |
| --- | --- |
| `isLocalizedModule_mk` | `IsLocalizedModule R⁰ (TensorProduct.mk R K A 1)` — via `isLocalizedModule_iff_isBaseChange` + `TensorProduct.isBaseChange` |
| `exists_smul_eq_one_tmul` | every `t ∈ K ⊗[R] A` has `r ∈ R⁰` with `r • t = 1 ⊗ a` |
| `one_tmul_eq_zero_iff` | `1 ⊗ a = 0 ↔ a` is `R`-torsion |
| `map_comap_eq` | `extension (contraction J) = J` for every ideal `J` of `K ⊗[R] A` |
| `exists_smul_eq_one_tmul_mem` | common denominators inside an extended ideal |
| `comap_map_eq_of_saturated` | `contraction (extension I) = I` for `R⁰`-saturated `I` |
| `saturated_of_flat_quotient` | `Module.Flat R (A ⧸ I)` ⇒ `I` is `R⁰`-saturated |

No axiom, no `sorry`, no new hypothesis field.  The whole file elaborates
without Lean warnings.

The intended minimality argument of the round plan is exactly the proof of
`comap_map_eq_of_saturated` composed with `saturated_of_flat_quotient`:

```text
same localization ⇒ for a ∈ contraction(J), some nonzero r has r·a ∈ I';
flat quotient ⇒ multiplication by r is regular on A/I';
therefore a ∈ I'.
```

The reverse inclusion is `Ideal.le_comap_map`.

## 5. Exact remaining open theorems

```text
closure_comul_stable    -- coideal descent from the generic fibre
closure_flat            -- R-flatness of O(G_R)/I  (Vasiu §4.3.7(3))
closure_fibre_reductive -- reductivity of every closed fibre
```

and, outside these structures, the two prerequisites already recorded in
`AE3_FLAT_SCHEMATIC_CLOSURE_TARGET.md`:

* a definition of a reductive group scheme (to instantiate
  `IsReductiveAffineGroup`);
* a source-faithful instance of `GenericFibreSubgroupData` with `G` a reductive
  subgroup of `GL` over one of Vasiu's bases.

## 6. Source-type status of fibre reductivity

Before:

```lean
IsReductiveFibre : Ideal D.R → Type max u v → Prop
closure_fibre_reductive : ∀ m, m.IsMaximal →
  IsReductiveFibre m ((D.R ⧸ m) ⊗[D.R] D.closureQuotient)
```

— indexed by a maximal ideal and a raw coordinate `Type`.

After:

```lean
IsReductiveAffineGroup :
  ∀ {k : Type u}, [Field k] → AffineGroupHopf.{u, max u v} k → Prop
closure_fibre_reductive : ∀ (m : Ideal D.R) [m.IsMaximal],
  IsReductiveAffineGroup (closureGroup.baseChange (D.R ⧸ m))
```

where `closureGroup : AffineGroupHopf D.R` is the **actual** affine group
`Spec (O(G_R)/I)` obtained from `ContractedClosureData.toHopfIdeal` via
`ClosedSubgroup.toAffineGroup`, and `baseChange (D.R ⧸ m)` is the actual base
change to the residue field.

Classification: still **external mathematics** (the project has no definition of
reductivity), but now **source-typed** — a property of an actual affine group
over an actual field, not of a raw `Type`.

## 7. Dependency direction

```text
GenericFibreSubgroupData          (data: R, K, ambient, genericIdeal)
        │
        ▼
ContractedClosureData             + closure_comul_stable
        │   ⇒ toHopfIdeal, toClosedSubgroup, closureGroup
        ▼
FlatClosureGroupData              + closure_flat
        │   ⇒ unique_of_same_generic_fibre
        ▼
ReductiveClosureTarget            + closure_fibre_reductive
```

Each later structure `extends` the previous one, so no field depends opaquely
on an earlier one.

## 8. Not done in this round

* Vasiu's flatness theorem — untouched, deliberately.
* The public Claim 5.9.2 closure migration: `SchematicClosure : Set AmbientGL`
  in `RequestProject/Conditional/AffineAmalgamatedGroup.lean` is unchanged, as
  are `closureMinimality`, `flatGenericDensity` and
  `amalgamatedGroup_eq_schematicClosure`.
* No Moonen endpoint was strengthened.

## 9. Verification

```bash
lake build RequestProject.Concrete.GenericFibreLocalization   # success, no warnings
lake build RequestProject.Open.FlatSchematicClosureTarget     # success, no warnings
bash scripts/run_semantic_gates.sh                            # gates: PASS
rg -n 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log        # no matches
lake build                                                    # success
```

Target H after this round:

```text
0 unsuppressed semantic-gate errors
0 unsuppressed semantic-gate warnings
30 gate regression expectations met
113 informational findings
```

Semantic gates: 0 warnings; the full Lean build still emits ordinary
linter/deprecation warnings that are outside Target H.
