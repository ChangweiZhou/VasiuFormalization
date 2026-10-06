# Actual Weierstrass cubic: domain and irreducibility

The constructed homogeneous coordinate quotient is now proved to be a domain over any coefficient domain. Its homogeneous zero prime is proved to belong to Proj, and its closure is the whole actual projective cubic. This proves irreducibility of that constructed scheme.

This is a checked prerequisite for the end-to-end pre-abelian-model construction. Actual coefficient base change, geometric integrality/connectedness of the family, the all-level producer and the final model remain open. Work continues from this checkpoint.

## Exact endpoints and hypotheses

All names below are in `VasiuICM.WeierstrassCubic`, in [WeierstrassCubicIrreducible.lean](../RequestProject/Vasiu/WeierstrassCubicIrreducible.lean).

- `dehomCubic_eq_zero_of_homogeneous`: for any commutative coefficient ring, a homogeneous element of the actual quotient whose Z-dehomogenization is zero is zero.
- `coordinateRing_isDomain`: if the coefficient ring is a domain, `CoordinateRing W` is a domain.
- `genericPoint`: constructs a point of the actual `projectiveScheme W` from the homogeneous zero prime, over a coefficient domain.
- `closure_genericPoint`: the closure of that singleton is the whole projective scheme.
- `projectiveScheme_irreducible`: the actual projective cubic is an `IrreducibleSpace` over a coefficient domain.

The first theorem assumes only `[CommRing A]`. The other four additionally assume `[IsDomain A]`. They require no discriminant unit, smoothness, group law, pre-supplied irreducibility, generic point, or assertion that the irrelevant ideal is proper. Singular Weierstrass cubics are included.

## What the proof constructs

The existing explicit Z-chart isomorphism and proved regularity of Z first give injectivity of dehomogenization on each homogeneous component. Mathlib's affine coordinate-ring domain theorem then proves the homogeneous zero ideal prime through the homogeneous-element criterion. Nontriviality comes from the existing coefficient augmentation.

Relevance of the zero prime is proved directly: the nonzero degree-one coordinate Z belongs to the irrelevant ideal. Hence that ideal cannot lie in the zero prime. The specialization order on Proj proves density of the constructed point, and therefore irreducibility.

The affine `NoZeroDivisors` witness is derived from Mathlib's definitionally identical coordinate ring. It is a proof-local typeclass bridge, not an additional caller hypothesis. No existing production field was removed in this tranche; the genuinely closed obligation is this previously missing generic domain/irreducibility prerequisite for the actual cubic.

## Focused verification

Accepted at **2026-10-06 18:55:02 UTC**, using Lean **4.28.0** and Mathlib **8f9d9cff6bd728b17a24e163c9402775d9e6a365**.

- **1 new named module check passed**, reusing **5 exact accepted prerequisite tuples**.
- **5 named `#print axioms` checks passed**; each closure is exactly `propext`, `Classical.choice`, `Quot.sound`.
- The exact external dependency closure was qualified before and after the check: **4,338 modules**, including **2,464 selected package-cache modules**; the input tuple and file identities were unchanged.
- The accepted check took 36.98 seconds including input qualification, with 3,351,859,200 bytes peak RSS. The compiler exited zero and its owned process group drained.
- Three earlier elaboration attempts were rejected and retained separately. Their error-recovery `sorryAx` outputs are not accepted proofs.
- No full-project build, broad semantic audit, or CI acceptance is claimed.

See the [focused verification index](../verification/cubic-domain-20261006/INDEX.json) and [exact axiom output](../verification/cubic-domain-20261006/axioms.log). The source and named artifacts are preserved with their receipt and reconstruction inputs in a verified private continuation checkpoint.

## Next mathematical obligation

Construct the actual coefficient-base-change square, starting with the affine coordinate-ring pushout for a ring map `A →+* B`. Then prove the Y-chart transport, compatibility of chart isomorphisms and the glued projective pullback. Only after that comparison can coefficient-specialized irreducibility be used as a theorem about actual geometric fibres.

The intrinsic relative genus-one/group structure, identification of the existing tripling map with multiplication, actual torsion/full-basis loci, arbitrary prime-to-p levels and forgetting maps remain distinct obligations. The accepted recursive 3-power marked-lift tower remains valid; pure 3-power levels are not a cofinal prime-to-p system. No CM-reciprocity detour or Va3-interface weakening is part of this tranche.

The actual all-level source, its adelic action/quotients, extension-property and healthiness arguments, generic comparisons, canonical descent and final pre-abelian integral model remain unfinished.
