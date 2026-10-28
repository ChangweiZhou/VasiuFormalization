# M321 — Uniform original-scalar Artin–Rees on actual projective chart matrices

For the SAME finite polynomial matrix over a noetherian coefficient ring,
one Artin–Rees exponent works on every actual partial-Laurent chart. The
proof applies Artin–Rees to finite modules over the polynomial ring and
transports the equality through the actual localization maps. The resulting
filtration equality uses the ORIGINAL coefficient ideal and scalar action.
It does NOT assert that Laurent terms are finite over the coefficient ring.

The range of the actual fixed-weight matrix is also proved to be precisely
the full localized range lying in that weight, via homogeneous decomposition.
Extraction of ideal multiples to fixed weights is still a pending next join;
pro-exactness and formal functions are NOT claimed.

Separately, the checked honest-flat structure-section comparison is upgraded
to an actual global SECTION ALGEBRA equivalence, with literal pure-tensor
formula q*(d) f*(s). Original appLE scalar actions are retained. This is flat
base change, not nonflat closed-fibre base change or completion/thickening
comparison.

Focused Lean 4.28 checks: ProjectiveAdicMatrixLocalizationV2 3.87 s;
ProjectiveAdicMatrixScalarFiltrationV1 4.38 s;
ProjectiveAdicMatrixWeightRangeV1 2.72 s;
StructureSheafFlatH0AlgebraEquivV1 14.53 s. Standard axioms only: propext,
Classical.choice, Quot.sound. Fixed serialized 180 s / 200000 heartbeats /
20000 synthesis heartbeats / 6500 MB. No failed candidates or artifacts.

The actual projective global-section/zero-kernel gluing inverse remains under
focused repair. Projective henselian effectivity, descended geometric
connectedness, unrestricted-source H0/Weierstrass remain open. No global
build/audit or CI pass claimed.
