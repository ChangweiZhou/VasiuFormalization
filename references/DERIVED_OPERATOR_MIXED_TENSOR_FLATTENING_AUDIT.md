# Derived operator mixed-tensor flattening audit

This audit concerns the three operators in §3.2 of `Vasiu_integral_models_streamlined.tex`.

## Already proved at the start of this round

- the canonical finite-free Hom–tensor equivalence;
- finite-free reflexivity;
- the dual-of-tensor equivalence;
- `End(M) ≃ M ⊗ M*`;
- `End(M)* ≃ M* ⊗ M`;
- ordinary two-factor carriers for `π₀`, `B`, and `B*`.

## Boundary assigned to this round

- canonical four-factor reassociation and permutation;
- a canonical binary-tensor / TensorPower-degree-two equivalence;
- three carrier equivalences to `MixedTensorComponent R M 2 2`;
- actual mixed tensors obtained by applying those equivalences to `π₀`, `B`, and `B*`;
- the resulting explicit three-member derived tensor family.

## Proved in Lean

- canonical four-factor interchange and outer/inner permutations, including forward and inverse pure-tensor formulas;
- a canonical, basis-independent `TensorProduct R M M ≃ₗ[R] TensorPower R 2 M`, including formulas in both directions and its dual specialization;
- the canonical grouped degree-`(2,2)` carrier;
- canonical flattening of all three operator carrier types;
- actual degree-`(2,2)` tensors obtained from the source-derived `π₀`, `B`, and `B*` operators;
- the explicit three-tensor family, whose degree is exactly four;
- recovery of each original operator by the inverse carrier equivalence.

## Still open and outside this round

- compatibility between operator conjugation/dual actions and the established mixed-tensor infinitesimal action;
- proof that the three mixed tensors recover the intended Lie algebra or stabilizer;
- perfect restricted trace and actual Killing-form geometry;
- root-`sl₂` and schematic reductivity.

## Important nonclaims

- Carrier flattening does not prove that the tensors are fixed by the target group.
- Degree four does not prove admissibility or reductivity.
- No Lie recovery follows merely from an invertible carrier transformation.
