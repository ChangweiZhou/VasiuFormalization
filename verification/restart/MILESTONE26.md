# Rebuilt Vasiu milestone 26 — proved generic differential trace comparison

Parent remote milestone: 94fe584c1e5f99437e56e98bcdae0d17a734f468.

The regular finite-free matrix differential trace now provably agrees, after the actual fraction-field differential map, with the canonical finite-separable field differential trace. The comparison is proved rather than assumed: first the field-basis matrix formula agrees on a·d(base b), then native formally-etale tensor spanning gives equality on all field differentials; literal localized-basis matrices and differential naturality transport the regular formula. A strengthened span induction covers all original algebra differentials without inventing a source-field action on target differentials.

The generic whole-chart theorem retains actual fraction fields and scalar towers as its explicit algebraic setting. Finiteness of the generic extension is derived from the localized whole-chart basis; separability is needed only for comparison to the canonical field trace. These inputs have actual geometric producers in preceding milestones, but their final original-action instantiation is still separate work.

`ActualChartDifferentialTrace` also constructs the actual original differential-section map on either WHOLE affine preimage chart, into polynomial differentials, using the original structural action and supplied chart basis. It proves its exact affine-Kaehler evaluation formula. No branch or local-field replacement occurs.

Four named final files passed focused fixed-limit Lean 4.28 checks; printed axioms are only propext, Classical.choice, Quot.sound. The all-differentials generic comparison final check took 23.73 seconds. Warnings in the small naturality kernel are retained. No global CI or repository-wide pass is claimed.

Remaining: instantiate the comparison with all original generic scalar actions; extend chart section maps to genuine sheaf maps through proved localization; derive overlap equality and glue. Numerical residues, Mittag–Leffler converse and relative H0 base change remain outside this milestone.
