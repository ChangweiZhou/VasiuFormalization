# M1263 — exact double-localization and compatible-pair adapters

For arbitrary commutative A and x,y:A, literal Ax=Away x, Ay=Away y and
Axy=Away(x*y) are retained. Their chart algebras are exactly the ring homomorphisms
awayToAwayRight x y and awayToAwayLeft y x. The two iterated Away rings are
canonically equivalent to Axy over their respective CHART bases, with exact scalar
readbacks. Both chart localization and scalar-tower certificates are checked.

Only the needed ONE-SIDED injection is proved: x regular on A implies Ay→Axy
injective. For an arbitrary projective Ay-module Py (not assumed free or finite),
the actual tensor map Py→Axy tensor[Ay] Py, v↦1 tensor v, is injective via flatness.
No Ax→Axy injection or y-regularity on A is asserted or used.

For arbitrary Px over Ax and Py over Ay and a given Axy-linear overlap equivalence
between their actual tensor basechanges, E is the literal compatible-pair submodule
of Px×Py: e(1 tensor u)=1 tensor v. Its A-actions are exactly Module.compHom along
the canonical A→Ax/Ay maps, with explicit scalar-tower proofs; no alternative model
or caller-supplied action is used. E→Px is injective using only the preceding Py
injection. Px projectivity and finiteness are not needed for this stronger thin leaf.
No finiteness, freeness or localization-recovery conclusion for E is assumed/proved.

Three named modules and independent exact-type/readback/standard-axiom checks passed
unchanged caps. Routine qualified API, explicit instance-context and scalar readback
repairs are preserved as rejected baselines, not accepted outputs. No resource
failure, cap change, new dependency or automatic-premise metadata policy.

M1262 must later be applied over Ay with t=map(x), never silently over A, because
Py need not be finite over A. STOP before finite-projective E embedding, finite/free
E, arbitrary sheaf H0 correspondence, Hopf/p-divisible/abelian extension or purity.
