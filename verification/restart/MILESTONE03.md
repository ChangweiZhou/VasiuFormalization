# Rebuilt original Ext-to-abelian-cohomology map

`VasiuICM.moduleExtToAbelianH X M n` maps the ORIGINAL module-derived
section group `Ext^{n}_X(O_X,M)` to native abelian-sheaf `H' n top`.
It uses exact forgetting and precomposition with the free-open map
representing the original unit section. Source Ext lives in universe u+1;
target Ext is the actual small universe-u sheaf cohomology. Both witnesses
and all functor properties are passed explicitly, without changing either
category or action.

This is an additive map, NOT an equivalence, not a trace, and not a claim
that geometric pushforward is exact. Exact connecting-class naturality is
still a separate next milestone. No lost415 theorem is claimed recovered.

Final focused check: exit0, unchanged200000/20000 heartbeats and6500MB,
29.66seconds. The two exported axiom reports contain only propext,
Classical.choice, Quot.sound. Its four dependencies are previously checked
rebuilt foundations plus exact original `ModuleSheafDerivedExt` at ea7784c.
