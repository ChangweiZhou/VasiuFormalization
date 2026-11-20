# Fermat's Last Theorem in Lean 4

Selected theorem closures in `RequestProject/External/FLT` are adapted from
Anthropic's [`fermats-last-theorem`](https://github.com/anthropics/fermats-last-theorem)
repository at commit `aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`.

The upstream work is licensed under Apache License 2.0. Its license and notice
are reproduced in this directory. Adapted source files carry their own
provenance and modification notices.

The checked-in closures currently provide:

- complex period-pair Weierstrass uniformization;
- the weight-four and weight-six Eisenstein identities for `PeriodPair.ofTau`;
- modularity, slash compatibility, and cusp limits for torsion `weierstrassP`
  values;
- a dense-open criterion implying that a scheme morphism is an open
  immersion;
- lifting of etale algebras and etale-scheme points over Henselian local
  rings;
- affine Weil restriction along a finite free extension, represented by an
  algebra with a natural points equivalence.
- a partial port (commit `6e837e75`) of the closure of global idelic Artin
  reciprocity in `RequestProject/External/FLT/Artin`: the Artin-symbol and
  adelic base-change definitions and the existence of admissible moduli; the
  not-yet-compiling donor modules are kept in `artin-pending/` with an
  inventory.

These are copied source proofs adapted to the Vasiu Lean 4.28 toolchain.  The
Vasiu project has no build-time or run-time dependency on an FLT checkout in
`Downloads` or elsewhere.  No whole FLT library, generated HTML, or foreign
`.olean` file is included.

The Vasiu-specific consumers live in
`RequestProject/Vasiu/StandardModularPeriodUniformization.lean` and
`RequestProject/Vasiu/StandardModularTauTorsionModularForm.lean`.  They apply
the copied closures to the represented modular period pair and reconcile the
upstream `(tau, 1)` convention with Vasiu's `(1, tau)` lattice convention.
