# AE.3 module base-change implementation report

Date: 2026-08-14
Scope: Target-O architecture inversion, Prompt 3 (`M₀ → M`)

## Outcome

`RequestProject/Conditional/AE3ModuleBaseChange.lean` implements the module
spine selected in `ARCHITECTURE_INVERSION_AE3_O_PI_R0_R_SELECTION.md`:

```text
M₀  free finite over R₀
│
├── M       := R ⊗[R₀] M₀
├── M₀[1/π] := R₀[1/π] ⊗[R₀] M₀
└── M[1/π]  := R[1/π] ⊗[R] M.
```

This is additive infrastructure.  It does not retype the existing public
`VasiuAE3ActualSourceData` package and does not claim that Target O is closed.
That package's old `Frac(R)` conflation remains the subject of Prompt 4.

## Constructed objects

- `ModuleBaseChange.BaseChangedModule` is definitionally
  `TensorProduct R₀ R M₀`; there is no independently chosen `M`.
- `toBaseChangedModule` is the canonical map `m ↦ 1 ⊗ m`.
- `baseChangedModule_free` and `baseChangedModule_finite` are instance-derived
  from the corresponding hypotheses on `M₀`; no free/finite hypothesis on `M`
  is accepted.
- `R0PiLocalizedModule` and `RPiLocalizedModule` are the literal tensor
  extensions defining `M₀[1/π]` and `M[1/π]`.
- `localizedBaseChangeEquiv` is the canonical equivalence

  ```text
  R[1/π] ⊗[R₀[1/π]] M₀[1/π] ≃ₗ[R[1/π]] M[1/π],
  ```

  built by composing the two relevant
  `TensorProduct.AlgebraTensorModule.cancelBaseChange` equivalences.

All rings and localization maps are reused from
`AE3PiLocalizationBase.lean`; no second `O`/`π` spine was introduced.

## Projector transport audit

An `R₀`-endomorphism `p : Module.End R₀ M₀` is transported to `M` and then to
`M[1/π]` with `LinearMap.baseChange`.  The module proves:

- the action on pure tensors;
- preservation of `p * p = p` after each base change;
- `rPiLocalizedEndomorphism_eq_conjugation`, identifying the two-step
  transport `R₀ → R → R[1/π]` with direct transport `R₀ → R[1/π]` through the
  canonical tensor-cancellation equivalence.

Thus projector compatibility is a theorem about constructed maps, not a field
whose witness can be selected by a caller.

## Regression protection

`RequestProject/Audit/GateTests.lean` now checks that:

- the required Prompt-3 declarations exist;
- all three module carriers reduce to `TensorProduct`;
- the localization comparison uses `cancelBaseChange`;
- endomorphism transport uses `LinearMap.baseChange`;
- the layer mentions neither `IsFractionRing` nor the old generic-fibre
  helpers.

`RequestProject/Audit/GateReport.lean` imports the module, so the widened G5a
whole-project scan includes it.

## Status and next dependency

Prompt 3's acceptance conditions are met: there is no decorative
scalar-extension proposition, the focused module and gate suite build, and the
module does not introduce a fraction-field layer.  Prompt 4 is next: deconflate
the public AE.3 package and retire its `K`/generic-ideal/closure fields without
discarding the separate §4.3.7 contraction library.
