# Properness supplies the uniform denominator scale

Prepared and checked 2026-10-09. The first check (actual35153, 9.639 seconds) stopped at
the donor's two RingHom.pi references, which are named Pi.ringHom in the
current Mathlib, plus one downstream definitional-equality error. Those
references are repaired. The singleton retry passed in actual39964 (terminal0,
9.011 seconds), tag nos-bounded-denominators-compat-20261009T0906. Its terminal
was handed directly to the Vasiu parent before further work. This is a separate
accepted module from the earlier torsion-specialization slice.

The next selected source is
`RequestProject/Reuse/AnthropicProperBoundedDenominators.lean`.
It proves
`AlgebraicGeometry.exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper`
from actual properness of a scheme over the fraction field. Given an open
cover and finitely many functions per member, it produces a single nonzero
base element that clears their values on a suitable member for every point
over the fraction field of a valuation ring.

This is the actual prerequisite invoked by the pinned
`NeronModelInfra.exists_modelFamily_finite_catchesIndexOnePoints_of_isProper`
producer. Its proof has no donor theorem dependency: the original imports are
only Mathlib and P2M.Util. The port retains the coordinate-evaluation,
ultraproduct, valuation-saturation, and valuative-extension argument while
removing packaging. It narrows imports to current Mathlib's valuative
criterion, ultrafilters, finite-filter operations, and ring/push tactics.

The source and provenance are isolated from the accepted checkpoint:
- Official snapshot:
  `reuse/anthropic-6e837e7/P2M/Sol/S_AlgebraicGeometry_exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper.lean`.
- Pinned upstream blob: `8114f05b9d03e60077062270edc0997e69487498`.
- Machine-readable provenance: `NOS_BOUNDED_DENOMINATORS_SOURCE.json`.
- Saved singleton check plan: `nos-bounded-denominators-plan.json` at the work root.

The donor is anthropics/fermats-last-theorem at
`6e837e75355538c7f80bab5b956861e86c4eacc2`, copyright 2026 Anthropic, PBC,
Apache-2.0. The existing LICENSE, NOTICE, and UPSTREAM_ATTRIBUTION.md apply.
The theorem name and mathematical hypotheses/conclusion are preserved.

## What follows if this port checks

The inspected next producer is the 414-line
`S_NeronModelInfra_exists_modelFamily_finite_catchesIndexOnePoints_of_isProper.lean`.
Its only external donor theorem is the uniform denominator result prepared
here. It also needs the genuine ModelFamily/pointGenericFibre definitions
from Def_NeronModelInfra_WeakNeronModel, which have not been ported yet.
That carrier must reuse the existing SchemeHomOver and RelativeGroupLaw
definitions instead of importing duplicate full donor carrier files.

The separate smoothening and group-model-gluing constructions still remain.
In the inspected smoothening source they require:
- Def_NeronModelInfra_SmoothnessDefect;
- smoothnessDefect_eq_zero_iff_apply_closedPoint_mem_smoothLocus;
- exists_forall_smoothnessDefect_le_of_smooth_pullback_snd;
- exists_hom_isIso_smoothnessDefect_add_one_le_of_smooth_pullback_snd;
- AlgebraicGeometry.Scheme.Hom.smoothLocus_le_preimage_of_isPullback.

No Néron model or NOS theorem is inferred from the bounded-denominator
statement alone. The appropriate next step is one focused model-family
construction, then source inspection of smoothness-defect geometry, not a
whole donor build.

