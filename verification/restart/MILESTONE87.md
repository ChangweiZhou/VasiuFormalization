# Rebuilt milestone 87 — SAME global differential on actual whole charts

The generic diagonal calculation is now attached to the original smooth curve and its supplied global differential frame ω. The actual affine structural map is proved equal to the original map composed with the affine chart, and its relative smoothness is derived. The algebraic differential coordinate is composed from the existing affine differential equivalence and the SAME supplied frame; its inverse at 1 is literally the restriction of ω.

For either actual projective-line coordinate chart and the original finite surjective g with its original base equation, the whole relative tensor Noether ideal equals the span of the differential coefficient of that actual g-coordinate. The coefficient reconstructs the actual differential section against ω. No chart frame, structural compatibility, principal ideal, or perfectness premise is added.

Focused checks: OriginalAffineDifferentialCoordinateV2 10.81s; ActualChartOriginalNoetherCoefficientV1 19.41s. Only standard axioms propext, Classical.choice, Quot.sound. Fixed Lean 4.28 caps unchanged; named checks only for these downstream imports. Rebuilt sources, not recovered lost artifacts.

Remaining: combine with genuine Noether=nativeDifferent and actual integral closure to construct trace duality, identify it with the literal regular/sheaf trace pairing, establish overlap extension/separation and compatible function gluing, and prove numerical detection/ML converse. These conclusions are not asserted here. No CI pass is claimed.
