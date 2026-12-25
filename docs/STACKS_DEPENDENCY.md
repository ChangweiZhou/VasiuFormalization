# Stacks dependency

Since the 2026-12 upgrade the project depends on
[AxiomMath/Stacks](https://github.com/AxiomMath/Stacks), pinned in `lakefile.toml` at
`d759079eeb1f37f8ae49e7c725b6b6838ac64a9e` (the revision built against Mathlib `b19a33d`, tag
`v4.37.0`; until 2026-12-25 it was `0fda226`). The project's own Mathlib pin is that same `b19a33d`; Stacks adds no second copy.

## Rules

* **Bridge files only.** Only `RequestProject/Bridge/Stacks.lean` and
  `RequestProject/Bridge/StacksSmoothNormal.lean` (a light file with the single fact that schemes
  smooth over a DVR are normal, so the modular endpoint does not pull in the descent files) import
  Stacks (`StacksFrontier.*`). Every other file that wants a Stacks result imports the bridge and uses
  the `VasiuICM.StacksBridge.*` name, so a Stacks bump touches only the bridge.
* **No new axioms.** Each bridge theorem ends with `#print axioms`; the allowed set is
  `propext`, `Classical.choice`, `Quot.sound`.
* **Statements are the project's.** A bridge theorem states the project's own hypothesis or
  input structure and proves it from Stacks; it never weakens a project statement to fit Stacks.

## What the bridge provides

| Bridge theorem | Stacks tag | Discharges |
|---|---|---|
| `isAffineHom_descendsAlong_fpqc` | 02L5 | descent of affineness along fpqc covers |
| `descentData_isFamilyEffective_of_isAffineHom` | 0245 | effectivity of fpqc descent for affine morphisms |
| `locallyOfFinitePresentationIsFppfLocalOnSource` | 02VM (via 036N) | `Va3.Dieudonne.Messing.LocallyOfFinitePresentationIsFppfLocalOnSource` |
| `contractedProductQuotient_inputs` | 02VM | the auxiliary fppf inputs of the contracted product |
| `isDomain_stalk_of_smooth_over_dvr` | 056S | the `hStalk` hypothesis of `normalFlatGenericClopenExtension_smoothTestClass` |
| `isDomain_and_isIntegrallyClosed_stalk_of_smooth_over_dvr` (in `StacksSmoothNormal.lean`) | 056S, 0567 | normality of smooth test schemes, for `ModularLevelwiseExtension` |
| `normalFlatGenericClopenExtension_smoothTestClass_of_dense` | — | the same theorem with only the density hypothesis left |

`RequestProject/Bridge/GeometricallyConnected.lean` is a Mathlib (not Stacks) bridge: it
derives `HasGeometricallyConnectedFibres` from Mathlib's `GeometricallyConnected`.

## Building

`lake build RequestProject.Bridge.Stacks` builds the needed part of Stacks from source (its
olean cache is not published). On the 4-core cloud machine this took about 20 minutes for the
descent files and longer for the regular-local-ring files.

The bridge imports single Stacks files, never `StacksFrontier.AlgebraicGeometry.Chow.*`:
the Chow library's import closure is large enough that loading it exceeds the default Linux
limit on memory mappings (`vm.max_map_count = 65530`, error "failed to allocate … after mapping
it failed"). For that reason the bridge repeats the ten-line proof of Stacks'
`isRegular_of_smooth_over_regular` instead of importing it. If a later bridge lemma needs a
heavier import, either keep the closure small the same way or raise the limit with
`sysctl vm.max_map_count=1048576` on the build machine.

## Bumping Stacks

1. Pick a Stacks revision whose `lake-manifest.json` pins the same Mathlib as this project, or
   bump Mathlib to that revision first.
2. Change `rev` in `lakefile.toml`, run `lake update Stacks`, rebuild the bridge, and fix only
   `RequestProject/Bridge/Stacks.lean`.
