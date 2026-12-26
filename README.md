# Vasiu Integral Canonical Model Formalization

Lean 4 formalization of parts of Vasiu's integral canonical model program.

Toolchain: Lean `v4.37.0`, Mathlib `b19a33d` (tag `v4.37.0`), with
[AxiomMath/Stacks](https://github.com/AxiomMath/Stacks) as a dependency imported only by
the bridge files `RequestProject/Bridge/Stacks*.lean` (see [docs/STACKS_DEPENDENCY.md](docs/STACKS_DEPENDENCY.md)),
and [TauCeti](https://github.com/TauCetiProject/TauCeti) `v4.37.0` imported only by `RequestProject/Bridge/TauCeti*.lean`
(see [docs/LEAN_4_37_MIGRATION.md](docs/LEAN_4_37_MIGRATION.md)).
The 68 files listed in `docs/HISTORICAL_CALLERS_EXCLUDED.md` still use an API the project
retired in October 2026 and are not built; migrating them is planned.

The current public specification is
[TargetMSourceFaithful](RequestProject/Vasiu/TargetMSourceFaithful.lean):
the full prime-to-p model is the inverse limit of finite quotients, has the
extension property, and carries its own independent full generic
identification. Smoothness of finite type belongs to the finite quotients.
Their extension statement is restricted to extensible pairs and remains
conditional on the appropriate descent theorem.

Finite-transition presentations of the actual quotient projections are
constructed from the tower and inverse-limit property, using the existing
geometric projection theorem.

The 2026-10-10 interface correction removes the legacy spine from that
public path. It is a conditional specification repair, not a construction
of the missing integral canonical model or a completed Vasiu theorem.

## Status

- Checked auxiliary geometry includes the universal elliptic group scheme,
  intrinsic invertible-level torsion, finite étale surjective Drinfeld towers,
  inverse-limit point projections, smoothening and identity-fibre frames.
- Genuine source-faithful component transfer, canonical Shimura comparison,
  Néron assembly, good reduction and healthy-regular extension remain open.
- Existing legacy source-package assemblers remain conditional on substantial
  source geometry; field counts do not measure mathematical completion.
- M1 is the actual nondegenerate modular A1 application and remains open.
  The advertised D_n^H application for n at least 4 is a separate later gate.

Finite-level EP and full-model finite-presentation counterexamples are
preserved. The invalid arbitrary downward pro-etale EP assertion in Va3
Remark 3.2.3.1(6) must not be used to strengthen the corrected interface.
This does not establish a fatal flaw in the main theorem.

## Current documents

- [Current frontier](CURRENT_FRONTIER.md)
- [Step-by-step program from M1 to Target M, 2026-12-25](docs/VASIU_ROADMAP_20261225.md) (in Chinese; notes and evidence in [docs/upgrade-and-roadmap-2026-12](docs/upgrade-and-roadmap-2026-12))
- [Authoritative roadmap](docs/VASIU_FULL_FORMALIZATION_ROADMAP.md)
- [Actual application boundary](docs/SOURCE_FAITHFUL_ACTUAL_BOUNDARY.md)
- [Continuation state](TASK_STATE.md)
- [Source ledger](SOURCE_LEDGER.md) (older entries: [docs/SOURCE_LEDGER.md](docs/SOURCE_LEDGER.md))

The historical abstract Main and legacy TargetMSpine/M1Production paths are
not the corrected public endpoint.

## Development policy

Use focused checks of changed sources and their immediate consumers. Reuse
accepted mathematics. Regenerate an unchanged artifact only when necessary
for a new consumer. Source packages count as assumptions until their
mathematics is constructed at the actual objects.

## Attribution

The repository includes Apache-licensed selected proofs from Anthropic's
Fermat's Last Theorem project, with pinned provenance and notices under
RequestProject/Reuse/Anthropic. It was also edited in part by
[Aristotle](https://aristotle.harmonic.fun); relevant changes retain their
existing attribution.

The attribution above concerns the selected reused sources, not a grant of
one blanket license for this entire repository. Preserve each donor's license,
notices and pinned provenance; verify the applicable terms before additional
reuse. This status clarification does not assign or change any license.
