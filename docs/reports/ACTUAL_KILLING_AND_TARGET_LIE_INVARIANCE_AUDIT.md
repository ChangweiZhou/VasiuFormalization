# Actual Killing form and target Lie invariance API audit

This audit records the pinned APIs used for the degree-four tensors in §3.2
and Proposition `prop:lie-recovery` of the source.

## Answers

1. **Canonical Killing form:** yes.  The declaration is the root-level
   `killingForm R L : LinearMap.BilinForm R L`, an abbreviation for
   `LieModule.traceForm R L L`.  It is not namespaced as
   `LieAlgebra.killingForm`.
2. **Base ring:** its definition and invariance API work over an arbitrary
   commutative ring.  The trace needs the represented module to be finite free
   for its intended trace behavior; the definition itself is available with
   the standard Lie-algebra/module instances.  This round specializes the
   target package to fields as requested.
3. **Invariance theorem:** yes.  The exact skew-adjoint formula is
   `LieModule.traceForm_apply_lie_apply' R L L x y z`, namely
   `κ([x,y],z) = -κ(y,[x,z])`.  The packaged invariant-form theorem is
   `LieModule.traceForm_lieInvariant R L L`.
4. **Adjoint representation:**
   `LieAlgebra.ad R L : L →ₗ⁅R⁆ Module.End R L`, with application theorem
   `LieAlgebra.ad_apply R L x y : ad x y = ⁅x,y⁆`.
5. **Subalgebra inclusion:** for `g : LieSubalgebra R L`, the Lie homomorphism
   is `LieSubalgebra.incl g : g →ₗ⁅R⁆ L`.  The underlying submodule is
   `g.toSubmodule`, whose linear inclusion is `g.toSubmodule.subtype`.
   There is no pinned declaration named `LieSubalgebra.subtype`.
6. **Finite/free instances:** they are not automatically inferred merely from
   `g : LieSubalgebra k (Module.End k M)`.  The dependent package must carry
   `Module.Free k g` and `Module.Finite k g`; these fields are installed as
   local instances when defining and proving facts about the actual Killing
   form.

## Other exact declarations

The relevant trace and linear-map declarations are `LinearMap.trace`,
`LinearMap.trace_eq_matrix_trace`, `LinearMap.trace_mul_comm`,
`LieHom.toLinearMap`, `LinearMap.compr₂`, `LinearMap.compl₂`,
`LinearMap.llcomp`, `LinearMap.dualMap`, and `LinearEquiv.ofBijective`.
`RequestProject/Scratch/ActualKillingFormAPIAudit.lean` pins these checks.

The implementation therefore reuses the library Killing form through the thin
source alias `actualKillingForm`; it does not introduce a second convention.

## Integral strengthening (current round)

`actualKillingForm` remains a thin alias of Mathlib's trace-of-adjoint Killing
form, now over `CommRing`.  The trace pairing, projector, Killing operator,
inverse Killing operator, carrier transport, and degree-four target-Lie
invariance theorems are all ring-general.  No invariance field was added to
`EndLieTraceKillingData`.
