# M1175 — actual DVR coefficient/full-local numerical regularity

Checked locally 2026-10-31 UTC. Logical predecessor M1174-final; remote still M1155 94a33e0f296b7bee9c0168548ca04c52e18725f9. Publication remains separately blocked.

## Exact result and original objects
For O:Type, CommRing O, IsDomain O, IsDiscreteValuationRing O, and IsUnit(3:O), every prime localization of the original coefficient CoordinateRing O satisfies maximal-ideal spanFinrank = height. The SAME Localization.AtPrime P of the original full prescribed Drinfeld limit ring satisfies this criterion as well. M1174 already provides Noetherianity. The coefficient numerical criterion is now produced, not assumed.

## Constructed ingredients
1. Every prime localization of O[X] satisfies the numerical criterion. The horizontal case constructs the genuine localization isomorphism to a prime localization of Frac(O)[X] and proves the original ring PID. The vertical generic point has a uniformizer generator and height1. At closed special-fibre primes, the residue-polynomial PID and actual quotient-ideal correspondence give two generators and height2. Prime classification is exhaustive.
2. The original coefficient ring is actually etale over O[C], via X mapped to its original c coordinate. A monic quadratic with explicit Bezout relation defines a standard-etale pair. Literal polynomial quotient and localization lifts give genuine two-sided inverse maps between that pair ring and the ORIGINAL CoordinateRing O. No replacement ring or assumed equivalence. Only3 is required invertible, not2.
3. Actual contracted-prime localRingHom maps produce flat local maps, formal unramifiedness/essential finite type, and extended-maximal-ideal equality. Pinned height formulas and generator bounds transfer the proved polynomial criterion to actual coefficient localization, then the checked same-ring transfer gives the full-local criterion.

## Checks
All12 modules have exact successful immutable probes and necessary importers under unchanged Lean4.28/pinnedMathlib/caps, serial. Terminal axiom prints contain only propext, Classical.choice, Quot.sound. Failed candidates excluded. No new donor software, predicates, axioms, target changes, or formal completion replacement.

## Remaining source gate
This does not prove that the full infinite-level affine scheme has Noetherian open neighborhoods, or that its full morphism is Mathlib Smooth/LFP. Before attempting such a potentially false global claim, audit exact Va3 component/local conventions. Genuine healthiness includes abelian-scheme extension, not just these numerical local criteria. Original M1 coverAllLevel_healthy and full Target M remain unchanged and unproved. See attached exact-source memo; its earlier coefficient-producer status is superseded by this milestone, not its neighborhood/target diagnosis.
