> Historical focused-check report; see README.md for the final publication scope and current gap boundary.

# Global section to rational germ: review boundary

Verification: the final source passed Lean 4.28.0 at the existing one-thread,
6500 MB, 180-second and default heartbeat bounds. All six additional exact
published prerequisites passed. Three theorem axiom reports contain only
propext, Classical.choice and Quot.sound. The first check found a reversed
naturality equality; changing its use to the symmetric equality fixed it.
The failed log is preserved separately. global-bridge-manifest.json records
the exact checked source and prerequisite hashes, receipt paths and limits.

The full declarations and proofs are in
RequestProject/Vasiu/ModuleGlobalPrincipalPartResidue.lean. Its section
variables and every hypothesis are included there; no hidden instance
asserts reciprocity, duality, or global liftability.

## Exact inputs and intended specialization

For a scheme X, module sheaves M and N, opens U <= V, and the ORIGINAL
sheaf map q : M -> N, the first quotient identity takes:

- an actual local frame eta of M on U;
- an ideal I in the original section ring C = Gamma(X,U);
- the already-constructed B-linear quotient equivalence
  E : Gamma(N,V) ~= C/I;
- injectivity of the ORIGINAL restriction Gamma(N,V) -> Gamma(N,U);
- the representative identity restriction(E^-1([c])) = q_U(c eta).

It proves E(q_V(w)) = [coefficient_eta(restriction(w))] for every original
section w on V. In particular V may be the entire curve. It does not assume
this formula, the desired residue conclusion, or any lifting of arbitrary
principal parts.

The rational-residue statement additionally takes the original split
augmentation sigma : C -> B, a Noetherian local domain D with split
augmentation tau, the actual augmentation-preserving algebra map phi : C -> D,
the regular original parameter t and its regular image, and the two proved
kernel equations. The ideal is ker(sigma)^(n+1). The residue factor g is any
power series; it may be the existing actual invariant-differential factor.
No unit-factor hypothesis is needed for this equality (only surjectivity
of the residue functional needed that hypothesis in the previous result).

The precise Vasiu substitution is:

- X = A.carrier;
- M = A.identityDivisorModule(n+1);
- N = A.identityPrincipalPartsModule(n+1);
- q = A.identityPrincipalPartsProjection(n+1);
- V = the whole preimage of the original affine base chart;
- U = the original affine identity chart;
- E and its representative formula =
  identity_principal_parts_pushforward_quotient_on_chart;
- restriction injectivity = the injective half of
  identityPrincipalParts_restriction_bijective;
- D = the actual identity stalk, phi = its actual germ algebra map;
- tau and the two kernel equations = the already-constructed aligned
  stalk augmentation;
- g = the already-constructed actual invariant-differential factor.

The original chart-quotient specialization and canonical normalization are now
checked in IdentityChartGlobalPrincipalParts on the isolated import-only
compatibility closure. See SPECIFIC_GLOBAL_SECTION_REVIEW.md and the complete
specific-check-manifest.json. The actual stalk/rational-residue specialization
remains a separate unclosed step.

## Normalization must remain visible

The separate canonical-section theorem retains i : O_X -> M and the equation
i_U(1) = t^n eta. It proves that coefficient_eta(i_U(a))/t^n is exactly
phi(a) in FractionRing D. Thus the fraction interpretation has the actual
structural-function normalization; an arbitrary frame cannot silently
replace the original dual Cartier frame.

The published specific quotient producer proves this equation internally
using its actual regularEquationSection and dualFrame, but omits it from
the public existential result. The new checked additive producer exposes
that already-constructed equation together with the SAME eta and E. The
current generic theorem does not assert that any frame witnessing the
weaker public statement automatically has this normalization.

## Finite trace / rational function reuse assessment

The pinned Mathlib contains Algebra.trace_localization, field/algebra trace,
RatFunc algebra, and Laurent-series embeddings. These are genuine reusable
algebraic inputs. Searches of the RatFunc, Kaehler, algebraic geometry and
trace sources found no theorem identifying the residue of a differential
trace with the sum of local residues, and no algebraic global residue
theorem on the projective line or a proper curve.

Consequently the global theorem cannot presently be closed by applying an
existing finite-trace or rational-function theorem. A finite-map proof is a
possible no-new-axiom route, but still needs new proofs of the separating
finite map, differential-trace compatibility, and the projective-line
residue calculation, with imperfect-field issues handled correctly.
Algebra.trace_localization concerns traces of ring elements; it is not the
missing residue/trace compatibility theorem.

Global vanishing and the residue-zero lifting converse remain unproved.

## Subsequent checked actual-stalk milestone

The actual identity-stalk rational-residue specialization is now checked in
AbelianIdentityGlobalPrincipalPartRationalResidue.lean. See ACTUAL_STALK_REVIEW.md
and stalk-check-manifest.json for its exact constructed data, full175-module
receipt closure, and remaining global-geometry boundary. Earlier statements
about that specialization being open describe the previous milestone only.
