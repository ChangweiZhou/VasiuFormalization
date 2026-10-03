# Actual transport of the legacy deck marking

The existing D = [[1,1],[0,-1]] is retained through the repository's exact
`deckIntGL`, `deckMatrix`, and `deckCoverPoint` definitions. The new consumer
constructs T = [[1,0],[1,1]] in GL2(Z), maps it to the actual integral adelic
group, and proves T D T inverse = S for the checked swap lift.

The construction goes beyond that matrix equality. Actual right translation
by T inverse descends to an equivalence of the principal-three double quotient;
its inverse is actual right translation by T. Kernel normality proves both
maps preserve the level. This equivalence intertwines right translation by the
existing deckCoverPoint with the previously checked swap translation. Hence the
transported classifier F_T(J,g) = adelicPeriodClassifyingMap J (g T inverse)
satisfies F_T(J,gD) = F_T(J,g).comp sigmaAlg, including the descended classifier
square. No desired action equation is an input and no level is relabeled.

StandardModularDeckMarkingTransport passed at 2026-10-03 09:34:31 UTC with no
warnings. All five printed axiom closures are exactly propext, Classical.choice,
and Quot.sound. Its eight existing dependencies passed focused checks without
source changes. A failed draft attempt containing two ambiguous theorem names
is preserved privately and is excluded from accepted evidence. No whole-project
build or GitHub CI run was run.

The result concerns actual cover-group adelic representatives and their
principal-level complex-point quotient. Identification of the ambient enlarged
level, retaining its toric factor, with the actual fixed-ring quotient carrier
remains open. Invariant-ring complex-point orbit fibres, the enlarged-level
comparison, canonical scheme identification and transport to the exact
production reflex-prime base remain separate steps. The production boundary
still erases its level and uses the old unquotiented carrier. The live
sourceComponent_smooth premise, legacy P/J actions and finite-quotient EP
interface T remain unresolved. No source-input count, S2, K-CERT, final O, M1,
or Target M gate closes here; the earlier broad-module limitations persist.
