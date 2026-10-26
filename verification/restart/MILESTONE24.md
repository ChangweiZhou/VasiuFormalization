# Rebuilt Vasiu milestone 24 — original affine differentials and generic trace

Parent remote milestone: 8e4b1506531810840c5a0329be97ea2e7b2bcabc.

`OriginalAffineDifferentialEquiv` packages the actual original affine differential-sections bijection as a linear equivalence under the original structural scalar action, and proves its exact restriction square. The underlying fixed-cap affine sections owner was rechecked after the execution reset, without changing its proof.

`FieldDifferentialTrace` constructs the actual generic field differential trace from the native formally-etale differential equivalence and scalar field trace. It proves the formula on every differential transported from the target, including literal differentials of target elements, and scalar linearity. Arbitrary field universes are retained. Finite/separable generic extensions are explicit algebraic hypotheses here; the preceding original geometric milestone already produces these on the actual map.

Both named final modules passed focused Lean 4.28 checks, each in approximately 8.47 seconds, at fixed 200000/20000 heartbeat limits and one job. Printed axioms are only propext, Classical.choice, Quot.sound. Harmless unused-section-variable warnings in FieldDifferentialTrace are retained. These are focused checks, not repository-wide CI.

Still open: prove that the finite-free regular matrix differential trace agrees with this generic trace and attach/glue the actual sheaf trace. No regularity, generic comparison, residue identity, Mittag–Leffler converse, or relative cohomology base-change result is asserted by this milestone.
