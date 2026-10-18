> Historical focused-check report; see README.md for the final publication scope and current gap boundary.

# Direct residue target: exact reuse and remaining argument

## Exact reduction on the existing carrier

For the original positive-divisor sequence, Vasiu already constructs
  delta_n : Gamma(P_n,top) -> Ext^1_A(O_A,O_A)
as identityPrincipalPartsDerivedObstruction. Its eq_zero_iff theorem proves
that delta_n(pi_n(w))=0 for every actual global divisor section w.
The existing global Kaehler frame gives O_A -> Omega_A (indeed an isomorphism).
Thus the precise missing comparison is
  Res_n(z) = tr_Omega(omega_* delta_n(z)),
where tr_Omega is a CONSTRUCTED trace on Ext^1_A(O_A,Omega_A).
Our checked stalk and overlap results identify Res_n with the actual local
fraction/Taylor residue and its off-identity regular coefficient. Once the
comparison is proved, vanishing for pi_n(w) follows immediately by additivity.
No further abstract cokernel or function-field comparison is needed for this
reduction.

Relevant original theorems:
- IdentityPrincipalPartsDerivedObstruction.lean:
  identityPrincipalPartsDerivedObstruction_eq_zero_iff.
- IdentityPrincipalPartsCechLifting.lean:
  identityPrincipalParts_lift_iff_cech_coboundary.
- IdentityPrincipalPartsDerivedCech.lean:
  identityPrincipalPartsDerivedObstruction_eq_zero_iff_cech.
All at VasiuFormalization commit60e6ff9e644d32529238742c2de31882fdb11022.
The Cech criterion proves liftability iff a literal original overlap difference
is a coboundary. It does not prove residue vanishes on the W-side restrictions.
Defining a Cech trace by residue and assuming that it kills those coboundaries
would assume the current gap; no such scaffold was introduced.

## Strongest genuine global duality reuse located

The arithmetic repository genuinely constructs, rather than assumes,
PNSerre.s3bTotalTraceMap and proves s3bTotalTraceMap_quasiIso for R a commutative
Noetherian ring, N>0 and an actual finitely presented sheaf F on projective
space P^N_R:
https://github.com/ChangweiZhou/arithmetic-cohomology/blob/03b36f2e8cb87677f89b0db236195dbfa1380832/RequestProject/PNSerreDuality/S3BLocalTrace.lean#L21-L41

Its existing geometric curve conversion in S3BSerreLocalMap/S3BSerreHomology
is specialized to NumberField K and LCIProjectiveFlatRelativeCurve over O_K,
with actual projective embedding/regular-immersion data. The original arbitrary
field-based AbelianSchemeCore supplies none of that projective embedding data.
The desired arbitrary-family Weierstrass presentation is downstream of the
current rank/RR gap, so using it here would be circular.

Aristotle P1Residue/P1TopResidue provide genuine explicit projective-line
Laurent-polynomial/Cech residue duality and contraction, not a general trace
on the original A. No directly applicable arbitrary-field proper-curve trace
plus local residue comparison was located in the inspected sources.

## Minimal unformalized mathematical argument

A direct proof requires the proper smooth curve trace and its local-duality
normalization, without needing the full nondegeneracy/rank conclusion:

1. Construct the structural proper trace on Ext^1_A(O_A,Omega_A), with the
   smooth relative-dimension-one dualizing identification. This must be
   constructed for the actual A, not supplied as a new hypothesis.
2. Compare the regular closed identity immersion's local trace with the
   principal-ideal resolution. Normalize it by Res(t^-1 dt)=1; on length-n
   principal parts this is exactly coefficient extraction. The existing
   weighted Taylor and finite-jet algebra supplies the local coefficient
   calculation, but not the global proper-trace compatibility.
3. Prove compatibility of that local trace with the original connecting map
   (transitivity of the proper/local duality traces). This gives the displayed
   Res_n=tr_Omega o omega_* o delta_n formula. Apply delta_n(pi_n(w))=0.

Step1 and the global compatibility in step3 are the substantive missing
geometric argument. This plan does not claim they are short Lean lemmas or
already formalized. Full Serre-duality nondegeneracy is unnecessary just for
vanishing; it may be needed later for the residue-zero lifting converse.

The finite-map alternative adds global carrier integrality, a finite
separating A->P1 construction, and differential-trace regularity/residue
comparison before the Aristotle P1 theorem can apply. It is not established
to be necessary or cheaper. Code is paused here rather than building broad
regularity/finite-map infrastructure or assuming W-side annihilation.
