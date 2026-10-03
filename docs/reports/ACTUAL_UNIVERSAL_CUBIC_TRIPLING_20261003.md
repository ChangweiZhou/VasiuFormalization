# Actual universal projective cubic and tripling morphism

For an arbitrary commutative ring R, put A = StandardModularIntegralLevelThree.CoordinateRing R. The constructed projective cubic E is now proved proper and smooth over Spec A. Its genuine zero section and projective negation isomorphism are constructed over this same base; negation is involutive and fixes zero.

The degree-nine division-polynomial tuple now defines an actual global scheme morphism E → E. The map preserves the original structure morphism and fixes the constructed zero section. On the actual affine source with ψ₃ inverted, its pullback is x ↦ N/ψ₃² and y ↦ Ω/ψ₃³, and the corresponding scheme restriction is proved.

## Construction and scope

The universal equation has a₂=a₄=a₆=0. The tuple is proved homogeneous of degree nine, satisfies the target cubic over every commutative coefficient ring, and takes [0:1:0] to itself. The target identity is proved by injective localization of the actual homogeneous cubic quotient at its regular Z coordinate, then quotient evaluation. No field/domain or unit-Z hypothesis remains in that identity.

The source Proj opens D₊(φY) and D₊(φZ) are proved to cover using the actual residue-field criterion. Explicit equal-degree fraction maps commute with product-chart transitions and glue to the scheme morphism. Coefficients are fixed. The existing model supplies the discriminant-unit premise. Properness and smoothness are over Spec A, the actual integral coefficient/moduli base.

## Exact endpoints

All names below have prefix VasiuICM.

- StandardModularUniversalProjectiveCurve.projectiveCurveToBase_isProper
- StandardModularUniversalProjectiveCurve.projectiveCurveToBase_smooth
- StandardModularUniversalProjectiveCurve.zeroSection_over
- StandardModularUniversalProjectiveCurve.negationIso_over
- StandardModularUniversalProjectiveCurve.negationIso_involutive
- StandardModularUniversalProjectiveCurve.zeroSection_negationIso
- StandardModularUniversalProjectiveCurve.projectiveTripling
- StandardModularUniversalProjectiveCurve.projectiveTripling_over
- StandardModularUniversalProjectiveCurve.zeroSection_projectiveTripling
- StandardModularUniversalProjectiveCurve.triplingAffineSourceι_projectiveTripling

## Verification

This frozen tranche contains 32 new or changed checked Lean sources and 32 matching focused receipts. Their recursive project inputs and proof-artifact hashes were matched before capture. 69 distinct printed declaration closures use only propext, Classical.choice and Quot.sound. There are 7 recorded linter warnings; see the per-module logs. The pinned toolchain is Lean4.28.0 and Mathlib8f9d9cff6bd728b17a24e163c9402775d9e6a365.

These are focused checks, not a new whole-project build or a CI acceptance claim. Previously published unrelated files are retained. Failed computation attempts, unused trimming helpers, probes, administrative state, caches and unchecked drafts are excluded from this publication.

## Still open

Coefficient-ring polynomial formulas commute with ring homomorphisms. An arbitrary cartesian scheme base-change comparison has not been proved by this tranche. No binary group multiplication, ambient group-scheme homomorphism interpretation, intrinsic zero-fibre/torsion comparison, or certified3-power/general prime-to-p tower is claimed.

The canonical Shimura-model obligation is independent: actual Artin/reflex-norm special-point reciprocity and canonical descent remain open. The represented reflex norm and its quotient by diagonal principal elements already exist, but are not a proof of the full Artin-kernel/Galois reciprocity theorem. Full extension-property/healthiness/production identification and the final Vasiu output remain open.
