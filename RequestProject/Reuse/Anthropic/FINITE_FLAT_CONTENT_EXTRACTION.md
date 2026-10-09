# Finite-flat content ideal extraction

Prepared 2026-10-09. This standalone extraction leaves the accepted provenance and manifests unchanged.

## Provenance and license

Donor: https://github.com/anthropics/fermats-last-theorem at commit `6e837e75355538c7f80bab5b956861e86c4eacc2`, copyright 2026 Anthropic, PBC, Apache-2.0. The adjacent `LICENSE` and `NOTICE` apply unchanged.

Source: `P2M/Sol/S_AlgebraicGeometry_exists_idealSheafData_comap_eq_bot_iff_of_isClosedImmersion_of_isFinite_of_flat.lean`, blob `22771ef2484c2a94f338208e8495ad0a983ca0ec`. The saved source is in `reuse/anthropic-6e837e7/` at that relative path.

Target: `RequestProject/Reuse/AnthropicFiniteFlatContent.lean`. The whole substantive donor proof is retained. Its auxiliary declarations live in `AlgebraicGeometry.AnthropicFiniteFlatContent`; its final theorem is exposed at `AlgebraicGeometry.exists_idealSheafData_comap_eq_bot_iff_of_isClosedImmersion_of_isFinite_of_flat`. The umbrella `Mathlib` import, `P2M.Util` import, wrapper namespace, and P2M export/reactivation commands are removed.

## Mathematical interface

For a closed immersion `i : Z ⟶ D` and a finite, flat, locally finitely presented morphism `g : D ⟶ T`, the theorem constructs an ideal sheaf `J` on `T` such that for every `h : T' ⟶ T`, the pullback of `J` along `h` vanishes if and only if the pullback of `i.ker` along `pullback.fst g h` vanishes. This is the original donor signature, with no additional assumptions or axioms.

The construction defines the content ideal using linear functionals, proves localization compatibility, glues an ideal sheaf over the affine opens, and proves both directions of the base-change vanishing criterion. Finite presentation plus flatness supplies the projectivity required in the forward implication.

## Explicit dependencies

- `Mathlib.AlgebraicGeometry.IdealSheaf.Functorial`
- `Mathlib.AlgebraicGeometry.Morphisms.Finite`
- `Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation`
- `Mathlib.AlgebraicGeometry.Morphisms.Flat`
- `Mathlib.Algebra.Module.FinitePresentation`
- `Mathlib.RingTheory.Finiteness.ModuleFinitePresentation`
- `Mathlib.RingTheory.Flat.EquationalCriterion`

No other RequestProject or P2M modules are imported. No Mathlib source is copied.

## Validation

The complete producer passed Lean 4.28.0 on its first actual compiler check: session `4211`, tag `20261009T040648Z`, exit 0, elapsed 8.590 seconds. The check used the shared exclusive `controls/compiler.lock` and the ordinary 6500 MB / 180 second limits. The checked `.olean` is saved beside the source. Log: `logs/AnthropicFiniteFlatContent-20261009T040648Z.log`. No source or API compatibility corrections were required, and no audit job was added. This establishes the standalone producer; it does not claim completion of the downstream Drinfeld representability construction.
