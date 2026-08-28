# Finite-free Hom–tensor boundary audit

## Pinned API findings

The executable checks are in `RequestProject/Scratch/FiniteFreeHomTensorAPIAudit.lean`.

1. **Canonical rank-one map.** Mathlib provides
   `dualTensorHom R U V : U* ⊗ V →ₗ[R] (U →ₗ[R] V)`, with
   `dualTensorHom_apply`. Its factor order is domain-dual first.
   The requested map `V ⊗ U* → Hom(U,V)` is therefore its composition with
   `TensorProduct.comm`; this project names that composite `rankOneLinearMap`.

2. **Finite-free perfectness.** Mathlib provides
   `dualTensorHomEquiv R U V : U* ⊗ V ≃ₗ[R] Hom(U,V)` under
   `[Module.Free R U] [Module.Finite R U]`. No finiteness or freeness hypothesis
   on `V` is needed by this stronger theorem. The based precursor is
   `dualTensorHomEquivOfBasis`.

3. **Hom–tensor orientation.** The pinned equivalence is
   `U* ⊗ V → Hom(U,V)`. The source-required orientation is
   `V ⊗ U* → Hom(U,V)`, obtained canonically by commuting factors first.

4. **Dual of a tensor.** Mathlib provides the canonical map
   `TensorProduct.dualDistrib R U V : U* ⊗ V* →ₗ[R] (U ⊗ V)*` and the
   finite-free equivalence `TensorProduct.dualDistribEquiv R U V` in that same
   orientation. This project exposes both it and its inverse as
   `finiteFreeTensorDualEquiv` and `finiteFreeDualTensorEquiv`.

5. **Double dual.** The canonical map is `Module.Dual.eval R U`. Finite free
   modules receive a `Module.IsReflexive` instance, and `Module.evalEquiv R U`
   is the corresponding equivalence. `Module.evalEquiv_toLinearMap` states that
   its forward map is literally evaluation.

6. **Coordinate formulas.** Relevant pinned results include
   `dualTensorHomEquivOfBasis`,
   `dualTensorHomEquivOfBasis_symm_cancel_right`,
   `TensorProduct.dualDistribInvOfBasis_apply`,
   `Module.Basis.sum_repr`, and
   `Module.Basis.sum_dual_apply_smul_coord`. The project proves the requested
   explicit inverse sum formula as
   `finiteFreeHomTensorEquiv_symm_apply_basis`.

7. **Universes.** The pinned declarations are universe-polymorphic: the ring,
   domain, and codomain may inhabit unequal universes. `Module.Dual R U` lives
   in `Type (max uR uU)`, and tensor/Hom carriers inherit the corresponding
   maxima. The formalization includes an unequal-universe regression example.
   Finite basis inverse formulas introduce a separate finite index universe.

## Exact requested names unavailable in pinned Mathlib

The exact names `TensorProduct.toLinearMap`, `Module.Dual.evaluation`,
`Module.Dual.evaluationMap`, `Module.Dual.toDoubleDual`, and
`Module.Dual.evalEquiv` are unavailable. The available replacements are the
specific equivalence's `.toLinearMap`, `Module.Dual.eval`, and
`Module.evalEquiv`. Basis declarations use the namespace `Module.Basis`; thus
bare `Basis.dualBasis`, `Basis.coord`, and `Basis.constr` require opening or an
alias and are not the pinned fully qualified names.

## Proved in Lean

- the canonical rank-one map `V ⊗ U* → Hom(U,V)` and its pure-tensor formula;
- its perfectness for finite free modules, with a basis-coordinate inverse
  theorem and a basis-free final forward map;
- canonical finite-free reflexivity and naturality under linear equivalences;
- canonical tensor-of-duals / dual-of-tensor equivalences and evaluation;
- canonical `End(M)` and `End(M)*` tensor carriers, with the latter explicitly
  distinguished from the trace pairing;
- canonical carrier spaces for the source's `π₀`, `B`, and `B*`, including the
  reflexivity simplification of the last carrier to `End(M) ⊗ End(M)`.

## Still open

- canonical reassociation and permutation of the four `M`/`M*` factors;
- equivalences between two ordinary tensor factors and tensor powers of degree two;
- flattening into the project's degree-`(2,2)` mixed-tensor convention;
- realization of `π₀`, `B`, and `B*` in `MixedTensorComponent R M 2 2`;
- operator/mixed-tensor infinitesimal-action compatibility;
- perfect trace restriction on the actual `𝔤_R`;
- the actual Killing-form construction and perfection;
- root-`sl₂` and reductive group-scheme recovery.

## Important nonclaims

A carrier equivalence does not prove integrality of the source tensors. The
Hom–tensor bridge does not prove stabilizer recovery. No reductivity conclusion
follows from these carrier identifications.
