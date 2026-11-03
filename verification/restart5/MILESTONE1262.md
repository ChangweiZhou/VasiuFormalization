# M1262 — common power denominator for a linear map

For any commutative A, t:A, finitely presented A-module P and n:Nat, every
A-linear g:P→(Fin n→Localization.Away t) admits N:Nat and A-linear
h:P→(Fin n→A) with map(h(z)(j))=map(t^N)*g(z)(j).
The numerator is a LINEAR map and the exponent is uniform in z and j.
No Noetherian, domain, regularity, projective/free, nonzero-t or denominator premise.
Zero coordinates are allowed. The literal algebraMap is unchanged.

Proof specializes the pinned finite-presentation localization lift separately to
coordinates, then multiplies their denominators in Submonoid.powers t. This avoids
introducing a new Pi-localization instance while proving the planned finite-Pi result.
Named export passed first try at unchanged caps. Independent exact-type consumer and
literal LINEAR-MAP equation passed with standard axioms. Its first unaccepted equation
consumer needed explicit Algebra.smul_def, not a mathematical change; failed source/log
preserved privately and never promoted. No new official dependencies or metadata policy.

This is only a denominator lemma on the reviewed module-extension critical path.
STOP before finite-projective equalizer embedding/freeness, vector-bundle/H0 bridge,
Hopf, Breuil, p-divisible and abelian extension. None of those conclusions is assumed.
