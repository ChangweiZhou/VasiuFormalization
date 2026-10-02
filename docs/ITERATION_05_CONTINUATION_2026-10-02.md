# Iteration 5 continuation: schematic-density uniqueness

## Checked result: 2026-10-02 14:21 UTC

The existing separatedness route for compact-kernel invariance now uses
fpqc-descended flatness and schematic density instead of the all-level
component's legacy smoothness and reducedness arguments.

This is a supporting S2 proof step. The legacy smoothness field and its other
finite-type/normalization consumers remain. S2, K-CERT, M1, Target M, the
0/17 roadmap count, and subsequent milestone work remain open.

## Mathematics

- `SchematicDominance.hom_ext_of_isSeparated`: morphisms into a separated
  relative scheme are determined after a schematically dominant source map.
  The proof factors through the relative equalizer, bounds its ideal-sheaf
  kernel by zero, and proves that its closed immersion is an isomorphism
- `GenericDominance.hom_ext_over_base_of_flat`: over a domain, the generic
  fibre of a flat scheme is schematically dense, so uniqueness needs neither
  reducedness nor smoothness of the source
- `descendedToAmbient_compact_invariant_of_isSeparated`: the actual all-level
  component uses the previously proved faithful-flat descent of flatness and
  the stronger uniqueness theorem
- The separatedness-based constructors and compact-quotient map now need
  a domain rather than a discrete valuation ring. The quotient map remains
  definitionally the existing categorical quotient map

No conclusion-shaped interface, custom axiom, `sorry`, or unsafe replacement
was introduced. The ambient separatedness premise is the existing geometric
hypothesis, not a new extension-property assumption.

## Focused verification

All eleven required checks in this continuation passed pinned Lean 4.28.0,
with unchanged source and project imports during each run. These consist of
the new foundation, the two modified modules, seven newly needed import
prerequisites, and the named `Va3ComponentNormalization` output required by
its downstream import. The earlier matched 129-prerequisite cache was reused.
No repository-wide build, global audit/report, or R6/R7 regression was run.

The four printed axiom closures are exactly `propext`, `Classical.choice`,
and `Quot.sound`:
- `SchematicDominance.hom_ext_of_isSeparated`
- `GenericDominance.hom_ext_over_base_of_flat`
- `Va3AmbientIntegralData.hom_ext_of_isSeparated`
- `Va3EffectiveGaloisComponentDescent.descendedToAmbient_compact_invariant_of_isSeparated`

### Changed proof source/artifact receipts

- `RequestProject.Conditional.GenericDominanceUniqueness`
  - Source SHA-256: `83e44f10b9a1646a13dd6438cd164a4642eb98ae918c254da6a3f5b1856b62d1`
  - Artifact SHA-256: `dcc4ea431553dddb07e862512ef1c2396911e977427e3d3f2b36dae513230f91`
  - Passed: 2026-10-02T14:19:14.686406+00:00
- `RequestProject.Conditional.Va3ComponentKernelInvariance`
  - Source SHA-256: `c75c0343eb38e3dbff4bc70beb943c68e8ea483b0ea329dfeac84c1601650698`
  - Artifact SHA-256: `95211efded8f3e544743cc69d663c1231d6b05de9568851f71107d92f1511e82`
  - Passed: 2026-10-02T14:21:35.120196+00:00
- `RequestProject.Foundations.SchematicDominanceUniqueness`
  - Source SHA-256: `807b462bffd18e7b19701630bdf4c99c85b45db4259cb0de6142dbb1885017f1`
  - Artifact SHA-256: `ce2a6c13ab1770dab7fd1c02ad005278601d11d064ca25579a6ff861e9982235`
  - Passed: 2026-10-02T13:28:33.278690+00:00

## Next mathematical work

The next written proof is actual fpqc descent of affine and integral
morphisms, via flat base change for global sections and descent of the
Γ–Spec comparison isomorphism. It is **not yet checked**. Its intended use
is to remove the finite-type detour from `descendedToAmbient_integral`.

A further source-faithful normality route uses relative integral closedness
of directed limits and the source's finite étale transitions. The existing
Hecke tower producer has finite transition proofs which the weak tower
interface currently forgets. Retaining the required affine transition
geometry and proving its normalization consequences remain work, not an
assumed completion.

All-level ambient translations, compact-quotient geometry, output correction,
and later roadmap work remain open.
