# Iteration 5 continuation: schematic-density uniqueness

## Scope and current status

The next S2 proof removes a use of the all-level component's legacy smoothness
hypothesis in compact-kernel invariance. This is a supporting proof step;
S2, K-CERT, M1, Target M, and the 0/17 roadmap count remain unchanged.
The other finite-type/normalization consumers, all-level ambient translations,
compact-quotient geometry, output correction, and later milestones remain open.

## Mathematical result checked

`SchematicDominance.hom_ext_of_isSeparated` proves that morphisms into a
separated relative scheme are determined after a schematically dominant
source change. The proof factors through the relative equalizer, bounds
its ideal-sheaf kernel by the zero kernel of the source change, and proves
that the resulting closed immersion is an isomorphism. It requires neither
reducedness nor smoothness of the source. This is an actual scheme theorem,
not an additional interface or cited theorem assumption.

The exact source passed pinned Lean 4.28.0 on 2026-10-02 at 13:28:33 UTC.
Its project imports and toolchain manifests were unchanged during the check.
The emitted artifact SHA-256 is `ce2a6c13ab1770dab7fd1c02ad005278601d11d064ca25579a6ff861e9982235`.

## Written integration, verification pending

- `GenericDominance.hom_ext_over_base_of_flat` specializes the result to a
  flat scheme over a domain, using the existing schematic-density theorem
  for its generic fibre
- `descendedToAmbient_compact_invariant_of_isSeparated` uses the already
  checked fpqc descent of component flatness and that specialization instead
  of component smoothness and reducedness
- Its base hypothesis, and the associated separatedness constructors, are
  weakened from a discrete valuation ring to a domain
- The compact-quotient-to-ambient map remains the same categorical quotient
  map; no new conclusion-shaped assumptions are introduced

These integrations are **pending focused Lean checks** in this checkpoint.
Only the required new dependencies and the previously non-emitted named
`Va3ComponentNormalization` artifact are being built. The prior matched
129-prerequisite cache is reused, not rebuilt. No repository-wide build,
global audit/report, or R6/R7 regression is part of this check.

## Source hashes

- `RequestProject/Foundations/SchematicDominanceUniqueness.lean`: `807b462bffd18e7b19701630bdf4c99c85b45db4259cb0de6142dbb1885017f1`
- `RequestProject/Conditional/GenericDominanceUniqueness.lean`: `83e44f10b9a1646a13dd6438cd164a4642eb98ae918c254da6a3f5b1856b62d1`
- `RequestProject/Conditional/Va3ComponentKernelInvariance.lean`: `c75c0343eb38e3dbff4bc70beb943c68e8ea483b0ea329dfeac84c1601650698`
