# Public AE.3 migration — frozen checkpoint

This file freezes the state of the repository *before* any public corrected-AE.3
signature migration is attempted.  It records what is finished, what is a
theorem, and what is still genuinely open.  It is a status record only: no
mathematics is asserted here that is not compiled in the modules named below.

## 1. Repository state at the freeze

* Working tree clean; everything below is committed.
* Toolchain: `leanprover/lean4:v4.28.0` (`lean-toolchain`).
* Full `lake build`: **success** (8317 jobs, no errors).
* Individually built and green:
  * `RequestProject/Concrete/AffineGroupBaseChange.lean`
  * `RequestProject/Concrete/GenericFibreLocalization.lean`
  * `RequestProject/Open/FlatSchematicClosureTarget.lean`
* Exact source scan over `RequestProject/**` (excluding `Scratch`):
  no `sorry`, no `admit`, no `axiom`, no `unsafe`, no `implemented_by`,
  no `native_decide` in executable position.  The only textual hits for
  `sorry`/`admit` are inside prose docstrings.
* Semantic gates (`scripts/run_semantic_gates.sh`):
  **0 errors, 0 warnings**, 113 informational findings.
* Panic scan of `AUDIT/build.log`: no `PANIC`, no `loose bvar`,
  no `lean_panic_fn`.

## 2. What is complete

### Base change of affine groups — complete
`RequestProject/Concrete/AffineGroupBaseChange.lean` (592 lines)

* Base change of Hopf ideals (`VasiuICM.HopfIdeal.baseChange`) with all three
  conditions re-established over the new base, and `baseChange_toIdeal`.
* Base change of affine groups (`VasiuICM.AffineGroupHopf.baseChange`), with the
  coordinate algebra computed (`baseChange_Coord`).
* Base change of affine-group morphisms (`AffineGroupHopf.Hom.baseChange`)
  in the correct contravariant direction, with `baseChange_tmul` and
  `baseChange_toBaseChange`.
* **Point-level universal property**:
  `VasiuICM.AffineGroupHopf.pointsBaseChangeEquiv :
   (G.baseChange S).Points B ≃* G.Points B`,
  with both computation rules `pointsBaseChangeEquiv_apply` and
  `pointsBaseChangeEquiv_symm_apply`.
* Base change of closed subgroups (`ClosedSubgroup.baseChange`), with
  `baseChange_ideal` and `baseChange_toAffineGroup_Coord`.
* Quotient/base-change comparison: `baseChangeQuotForward`,
  `baseChangeQuotBackward` and the algebra equivalence
  `baseChangeQuotAlgEquiv`, i.e. `S ⊗ (A/I) ≅ (S ⊗ A)/(S ⊗ I)` in the form
  needed by the closure layer.

### Generic-fibre localization — complete
`RequestProject/Concrete/GenericFibreLocalization.lean` (221 lines)

* `VasiuICM.GenericFibreLocalization.map_comap_eq` — extension–contraction:
  every ideal `J` of `K ⊗[R] A` is the extension of its contraction.
* `VasiuICM.GenericFibreLocalization.comap_map_eq_of_saturated` — an ideal
  saturated with respect to the nonzero divisors of `R` is recovered from its
  extension to the generic fibre.
* Saturation from flatness of the quotient, which is what feeds the minimality
  theorem below.

### Generic-fibre recovery — a theorem, not an assumption
`RequestProject/Open/FlatSchematicClosureTarget.lean`

* `VasiuICM.GenericFibreSubgroupData.map_contractedIdeal_eq :
   Ideal.map D.toGeneric D.contractedIdeal = D.genericIdeal.toIdeal`.
* Likewise the counit and antipode conditions of the contracted ideal are
  theorems (`counit_eq_zero_of_mem_contractedIdeal`,
  `antipode_mem_contractedIdeal`) and are **not** fields of any source
  structure.

### Flat-minimality — a theorem, not an assumption

* `VasiuICM.GenericFibreSubgroupData.eq_contractedIdeal_of_flat` — any ideal
  `I'` with `R`-flat quotient and the same generic fibre equals the contracted
  ideal, re-exported as
  `FlatClosureGroupData.unique_of_same_generic_fibre`.

## 3. What the flat schematic closure target still assumes

`RequestProject/Open/FlatSchematicClosureTarget.lean` is layered so that exactly
three inputs remain external, and each of them is genuine source mathematics
rather than a typing shortcut:

1. **coideal descent** — `ContractedClosureData.closure_comul_stable`:
   `Δ_R(I) ⊆ I ⊗ O(G_R) + O(G_R) ⊗ I`.  This does *not* follow from the
   corresponding statement over `K` without an exactness input.
2. **flatness** — `FlatClosureGroupData.closure_flat`:
   `Module.Flat R (O(G_R)/I)`.  Vasiu §4.3.7(3) makes flatness a separate
   requirement; torsion-freeness over these bases does not give it.
3. **fibre reductivity** — `ReductiveClosureTarget`, whose reductivity predicate
   is an explicit parameter, now consuming an actual `AffineGroupHopf` over the
   residue field (the base change of the actual closure group) rather than a
   raw coordinate `Type`.

## 4. What had *not* been done at this checkpoint (historical; superseded 2026-08-10)

> **Superseded.**  Everything in this section describes the state at the date of
> this checkpoint only.  The public AE.3 signatures have since been migrated;
> see `PUBLIC_AE3_SCHEMATIC_CLOSURE_MIGRATION_REPORT.md` and
> `PROJECT_STATUS.md`, which are authoritative.  The residual items that are
> still true are listed in `POST_PUBLIC_AE3_HOSTILE_AUDIT.md`.

* **Public AE.3 signatures: not yet migrated** *(no longer true)*.  At the time,
  the public corrected-AE.3 chain still used the older detached carriers:
  * `LocalAffineGroupDescentData` (local affine group carrier);
  * `AffineGroupDescentEffectivity` (descended group + unrelated coordinate
    ring);
  * the set-level `SchematicClosure : Set AmbientGL` closure field.
* Reductivity and smoothness are still external predicates; nothing here
  formalizes either notion.
* Target M remains open: no Shimura-theoretic instance or integral canonical
  model has been constructed from first principles.
* Target H (hygiene) remains closed, and was not weakened to obtain any of the
  above.

## 5. Reproduction

```bash
lake build RequestProject.Concrete.AffineGroupBaseChange
lake build RequestProject.Concrete.GenericFibreLocalization
lake build RequestProject.Open.FlatSchematicClosureTarget
bash ./scripts/run_semantic_gates.sh
rg -n 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log
lake build
```
