# M299 — Original quotient overlap scalars, syzygy producer and shifted homology input

Predecessor: M298, 7b1e2814cbff41bef54ddafcc053a6a547628eee.

Actual sections of the SAME closed subscheme on a nonempty coordinate overlap have a canonical quotient-ring equivalence with weight-zero Laurent coordinates modulo the original transported ideal. Its quotient-mk/app readback is checked, and the equivalence is upgraded to an R-algebra equivalence using the literal original structural map and native quotient R-action.

Over a noetherian base, an actual homogeneous polynomial matrix now produces a finite homogeneous predecessor matrix with exact range equal to its kernel and a finite homogeneous next kernel. No predecessor or exactness is supplied, and no free kernel is assumed.

A finite shifted biproduct of the actual weight cochain complexes has finite native homology, using canonical native additive-functor/biproduct comparisons. Its canonical degreewise Pi comparison is constructed; identification with chart-first shifted terms is still separate.

Exact checks: ProjectiveIdealLaurentQuotientSectionsV3 (16.81s), ProjectiveIdealLaurentQuotientScalarV1 (7.21s), PolynomialHomogeneousMatrixSyzygyV1 (3.68s), OrderedLaurentShiftedBiproductHomologyV2 (7.66s). Exit zero under unchanged caps; printed axioms only propext, Classical.choice, Quot.sound.

Open: actual quotient restriction and global-section kernel join, finite shifted chart-first comparison, original finite partial-syzygy cochain assembly/induction, proper coherence, descended geometric connectedness, unrestricted-source relative H0/Weierstrass. No finite resolution or completed coherent/proper finiteness claim. No global audit/build.
