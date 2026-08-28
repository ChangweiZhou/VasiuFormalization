# Derived projector/Killing-pairing boundary audit

## Source boundary audited

This round isolates the first pure-module paragraph of Proposition
`prop:lie-recovery` in `Vasiu_integral_models_streamlined.tex`.  It assumes a
direct decomposition `E = 𝔤_R ⊕ C` and a supplied perfect equivalence
`β : 𝔤_R ≃ 𝔤_R*`; it derives all three operators rather than accepting them as
arbitrary maps.

## To prove in this round

- a direct-sum decomposition gives an integral projector;
- the projector has the expected range and kernel;
- a perfect pairing on the direct summand extends by zero to the ambient module;
- the inverse pairing extends by zero on the complementary dual summand;
- the two extended maps compose to the primal and dual projectors;
- the restriction of `B` to `𝔤_R` is a linear equivalence with `𝔤_R*`.

## Still outside this round

- construction of the trace-orthogonal complement from a perfect trace form;
- proof that the supplied pairing is the actual Killing form;
- proof that the Killing form is perfect at the relevant primes;
- conversion of `π`, `B`, and `B*` into elements of `(W ⊗ W*)^{⊗ 2}`;
- Chevalley root decomposition;
- integral truncated exponentials;
- construction of root subgroups and the torus;
- smooth reductivity and identification with the schematic closure.

**Operator-level `π`, `B`, and `B*` are not yet the mixed tensors used by
Faltings; a later finite-projective tensor–Hom bridge is required.**

## Final audit

### Proved in Lean in this round

- direct-sum projector construction and its exact image/kernel;
- extension and restriction of dual functionals;
- extended perfect pairing and inverse;
- `B*B = π` and `BB*` equals the dual projector;
- the first pure-module paragraph of the source's Lie-recovery proof.

### Still primitive source-specific geometry

- the trace-orthogonal direct-sum decomposition;
- perfection of the actual Killing form;
- integrality of `π₀`, `B`, and `B*` on all enveloping lattices;
- finite-projective conversion to degree-four mixed tensors;
- root-`sl₂` nilpotence and truncated exponentials;
- root and torus subgroup construction;
- smooth reductivity and schematic closure.

### Important nonclaim

**The operator identities do not imply integral reductivity.**
