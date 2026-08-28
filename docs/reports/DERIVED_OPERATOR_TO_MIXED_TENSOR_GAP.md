# Derived operator to mixed-tensor gap

## Completed carrier, action, and target-invariance bridge

The canonical finite-free, basis-free bridge is complete through the actual
forward target-Lie invariance required in §3.2 and Proposition
`prop:lie-recovery`:

- `V ⊗ U* ≃ Hom(U,V)` and finite-free reflexivity/tensor duality;
- `M ⊗ M* ≃ End(M)` and `End(M)* ≃ M* ⊗ M`;
- canonical trace pairing on `End(M)` and its adjoint invariance;
- Mathlib's actual Killing form `Tr(ad_x ad_y)`, with symmetry and invariance;
- the trace-orthogonal decomposition from perfect restricted trace;
- target-adjoint stability of the orthogonal complement and equivariance of
  the canonical projection;
- derived invariance of `π₀`, the actual Killing extension `B`, and its inverse
  extension `B*` (none stored as an invariance field);
- canonical degree-four mixed tensors and equivariance of every carrier
  conversion;
- forward inclusion of the actual target Lie algebra in the three-tensor
  infinitesimal stabilizer Lie algebra.

No reverse stabilizer statement is asserted.  The three operators may have
additional infinitesimal symmetries, including centralizer directions.

## Remaining source-specific wall

The remaining inputs and deductions are precisely:

- perfectness of the restricted trace form at the source's good primes;
- perfectness and integrality of the actual Killing form at those primes;
- the root-`sl₂` nilpotence bound;
- integral truncated exponentials;
- root and torus subgroup reconstruction;
- smooth reductivity and schematic-closure equality;
- any reverse stabilizer inclusion required by the separate locus family.

## Integral base-ring closure (current round)

The operator-to-mixed-tensor transport and final forward stabilizer inclusion
now hold over every commutative ring with the stated finite-free and perfect-form
hypotheses.  The former field-only result must not be read as the integral
admissibility step; that restriction has now been removed.  Source-specific
perfectness and all later reductivity/schematic-closure obligations remain open.
