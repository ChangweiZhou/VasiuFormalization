# First geometric slice toward NOS

Prepared and checked 2026-10-09. All three selected port modules passed Lean
4.28.0. No donor build or audit was run.

- Actual session 97259: AnthropicUnramifiedRigidity passed in 2.666 seconds;
  AnthropicLocalTorsionRigidity passed in 2.706 seconds. Tag for both:
  `nos-local-torsion-20261009T0857`.
- The first wrapper check in that session stopped at one missing automatic
  formal-unramified pullback instance. The proof now explicitly invokes the
  existing `MorphismProperty.pullback_snd` base-change theorem.
- Actual session 78267: Crystalline.LocalTorsionSpecialization passed in
  5.082 seconds. Tag: `nos-local-torsion-wrapper-20261009T0900`.
- Both compiler turns were handed back immediately at terminal output.

## What this slice proves

1. A formally unramified, locally finite type, separated morphism has an open
   and closed diagonal. Relative maps from a preconnected scheme which agree
   after pullback along one nonempty test map are therefore equal.
2. For a commutative relative group over a local ring, multiplication by an
   invertible integer is formally unramified. The affine chart through the
   image of the closed point under the identity section contains the entire
   identity section. This supplies, rather than assumes, the affine
   neighborhood needed by the already checked square-zero proof.
3. Restriction of invertible torsion sections is injective, both for the
   donor point predicate and for sections of the existing actual scheme
   `G.torsion n`. In particular, restriction to a local test ring's residue
   field is injective.
4. The existing `AbelianSchemeCore` gets the residue-specialization
   corollary without a new carrier or a finite-flat torsion assumption.

This is geometric uniqueness for integral sections. It does not extend a
generic-fibre point, construct a Néron model, establish a nonproper torsion
bound, or prove NOS.

## License and source mapping

Donor: https://github.com/anthropics/fermats-last-theorem
Pinned commit: `6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC; Apache-2.0. The existing LICENSE, NOTICE, and
UPSTREAM_ATTRIBUTION.md in this directory apply.

The exact official file paths, upstream blob SHAs, URLs, and imports are
recorded in NOS_SOURCE_MANIFEST.json. Retrieved source is retained under
`reuse/anthropic-6e837e7/`; these ten targeted files are not a build closure.

- `AnthropicUnramifiedRigidity.lean` extracts
  `S_AlgebraicGeometry_eq_of_comp_eq_of_formallyUnramified_of_preconnectedSpace.lean`.
  The proof is the donor's clopen-diagonal argument. Packaging is removed and
  imports are narrowed to the current Mathlib.
- `AnthropicLocalTorsionRigidity.lean` extracts the local affine-chart
  argument from
  `S_GoodReductionJacobian_RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.lean`
  and the uniqueness proof from
  `S_GoodReductionJacobian_RelativeGroupLaw_eq_of_isTorsionPoint_of_comp_eq.lean`.
  The already ported affine-unit-neighborhood infinitesimal theorem replaces
  700 lines of duplicated donor algebra. The point restriction map and
  injectivity corollaries are new assembly of these proofs.
- `Crystalline/LocalTorsionSpecialization.lean` transfers formal
  unramifiedness along the proved equality
  `toAnthropicRelativeGroupLaw_schemeNsmul`, then applies the diagonal
  argument to the existing actual torsion pullback. It imports the existing
  AbelianSchemeCore, not a duplicate abelian/group carrier.

## Bounded dependency inspection

The full official existence-form NOS theorem splits into:

1. Néron-model existence from an abelian generic fibre over a henselian DVR:
   `exists_neronModelPropertyBundle_genericFibre_iso_of_abelianSchemePropertyBundle_of_henselianLocalRing`.
   Its inspected proof constructs bounded affine models, smoothens them,
   glues a group model, and derives the Néron mapping property.
2. Good reduction for that Néron model from inertia-fixed torsion:
   `abelianSchemePropertyBundle_of_neronModelPropertyBundle_of_forall_specMap_comp_eq_self`.
   Its inspected proof combines torsion specialization with the
   nonproper-special-fibre bound `c * m ^ (2*d - 1)`.

Full rational markings permit replacing the general inertia/valuation
specialization branch by
`exists_injective_specialize_isTorsionPoint_of_smooth` at R' = R and L = K,
once the actual Néron model exists. This donor specialization proof uses the
Néron mapping property for existence and the torsion rigidity theorem ported
here for injectivity. The present slice removes that injectivity dependency;
it does not replace extension by a new hypothesis.

## Exact remaining geometry and next smallest foundations

The complete NOS port is still blocked by unported producers, rather than an
interface mismatch:

- Néron model: the inspected
  `exists_modelFamily_finite_catchesIndexOnePoints_of_isProper` depends on
  the properness-based bounded-denominator theorem
  `AlgebraicGeometry.exists_ne_zero_forall_exists_mul_appLE_mem_range_algebraMap_of_isProper`.
  The inspected smoothening producer
  `exists_smooth_hom_isIso_genericFibre_lift_of_isIndexOneExtension` depends
  on smoothness-defect zero/smooth-locus equivalence, a uniform defect bound,
  and a modification decreasing the defect:
  `exists_hom_isIso_smoothnessDefect_add_one_le_of_smooth_pullback_snd`.
  These actual constructions remain absent; no conclusion is obtained merely
  by declaring a NeronModelPropertyBundle.
- Nonproper torsion bound: the inspected
  `forall_isProper_or_exists_natCard_isTorsionPoint_le_mul_pow` needs
  construction of the identity component with finite index and the connected
  bound `isProper_or_natCard_isTorsionPoint_le_pow_sub_one`.
  An n² rational-torsion count can contradict the dimension-one bound only
  after those geometric producers and the model exist.

The next self-contained candidate should be chosen from the
properness-based bounded-denominator producer or an identity-component
construction after inspecting its own direct source. Neither is claimed
small or already available. The smoothness-defect machinery should not be
silently imported through a whole-repository build.

## Checking contract

The specific sequential check plan is
`nos-local-torsion-specialization-plan.json` at the work root. Compile only
the three new modules, in that order, using the existing lean-check.sh
against Lean 4.28 and its existing Mathlib artifacts. Existing imported
modules already have local oleans. Do not compile donor snapshot files or
add audit modules. If an import/API issue appears, repair only this slice
and rerun its changed module and affected downstream module(s). A successful
check validates this slice, not the full NOS theorem.

The separate source-ready bounded-denominator port and its status are tracked
in NOS_BOUNDED_MODELS.md and NOS_BOUNDED_DENOMINATORS_SOURCE.json. They are not
part of this three-module accepted slice.

