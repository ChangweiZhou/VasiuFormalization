# M128 — Original positive-divisor Čech H1 on every field cover

Over any field, every Čech 1-cocycle of the ORIGINAL O((n+1)e) on ANY requested open cover is a coboundary. This includes the actual finite affine cover used by the relative tensor complex. No perfect-field assumption is imposed.

CechH1RefinementDescent glues corrected sections b_a+c_(r(a),i), so it does not falsely assume refinement pieces assigned to i cover W_i. CechH1TwoOpenPatching solves restricted cocycles on two opens, glues their overlap difference, splits that difference, and glues corrected cochains on the unchanged original cover. The original-family consumer supplies a produced finite map to P1 and its two affine preimages, actual affine localization/refinability, and overlap splitting from the already-proved native derived H1 vanishing and Mayer–Vietoris exactness.

Successful fixed-limit Lean 4.28.0 checks: CechH1RefinementDescentV1 (3.33 seconds), CechH1TwoOpenPatchingV2 (3.92 seconds), OriginalPositiveDivisorFieldCechH1V2 (12.63 seconds). All printed endpoint axioms are among propext, Classical.choice, Quot.sound. Promoted source bytes match successful immutable candidates.

The conclusion is cycles=coboundaries, NOT surjectivity of d0 onto all C1. The exact actual field-fibre pullback complex and linear d1 consumer are subsequent joins. No relative H1 finiteness or finite complex is inferred. Positive-divisor arbitrary base change and finite local freeness remain open. Publication is pending approval; no remote commit is claimed.
