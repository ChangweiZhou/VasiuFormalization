# M320 — Actual closed-fibre effectivity descends through the produced Chow cover

The closed-fibre clopen descent now uses the literal scheme-theoretic fibre,
its original fibre inclusion, and a constructed morphism between the original
fibres. Effectivity on an actual proper surjective cover implies effectivity
on the original proper target over the SAME local base.

For an original irreducible proper locally-finitely-presented scheme over a
noetherian local ring, the actual projective Chow cover reduces this property
to effectivity for closed immersions in finite-coordinate polynomial Proj.
PROJECTIVE EFFECTIVITY REMAINS AN EXPLICIT HYPOTHESIS, not a proved theorem.
No reducedness or global-section-finiteness assumption is needed for this
conditional geometric reduction.

The literal closed-fibre clopen property is also proved equivalent to
surjectivity on actual global idempotents under the original fibre restriction.
This connects the route to the checked nilpotent reduction transfer.

Focused checks: ProperSurjectiveClosedFibreClopenEffectivityV1 4.37 s;
IrreducibleProperClopenEffectivityReductionV2 11.61 s;
ClosedFibreClopenIdempotentEffectivityV1 4.45 s. Lean 4.28, fixed serialized
180 s / 200000 heartbeats / 20000 synthesis heartbeats / 6500 MB; printed
axioms only propext, Classical.choice, Quot.sound. Interrupted V1 Chow
snapshot has no terminal receipt and is excluded; V2 is fully checked.

Open: actual projective henselian effectivity/completion comparison, its
extension from irreducible targets, descended geometric connectedness, and
unrestricted-source H0/Weierstrass. No global audit/build or CI pass claimed.
