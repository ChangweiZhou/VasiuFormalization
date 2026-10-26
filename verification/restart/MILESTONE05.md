# Rebuilt exact connecting-class and valuative adapters

## Original cohomology bridge

`exactFunctor_mapExt_extClass` preserves the NATIVE short-exact-sequence
Ext class, including its sign. The proof maps distinguished triangles and
uses fully faithful degree-zero embedding plus the actual mapped epimorphism.
It is not a replacement class or equality-of-kernels criterion.

`moduleExtToAbelianH_sectionConnecting` now proves equality between the
image of the ORIGINAL module connecting obstruction and the literal native
mapped-SES abelian class, represented by the same original section.
The mapped SES, exact functor, source/target Ext universes and section map
are all constructed, not additional comparison assumptions.

## Geometry intermediate

`ProperStalkLifts` constructs a compatible original stalk map from properness
and an ACTUAL valuation-ring stalk instance. Its every-stalk version handles
the generic field stalk separately and still explicitly requires nongeneric
DVR stalks. Those original-curve DVR instances, P1 coordinate maps and
finiteness remain subsequent obligations. No original finite map is claimed.

All three named finals passed focused fixed-cap checks. Their exported axiom
reports contain only propext, Classical.choice, Quot.sound. This package is
new reconstruction; no lost415 source or complete trace/residue theorem is
claimed recovered. Exact original ModuleGlobalSectionHom and
ModuleSectionConnectingMap prerequisites were independently rechecked.
