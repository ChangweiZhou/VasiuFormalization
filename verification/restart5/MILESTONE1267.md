# M1267 — recovery of both literal chart modules

For arbitrary modules Px over Ax=Away x and Py over Ay=Away y, and an Axy-linear
transition e between their tensor basechanges (Axy=Away(x*y)), the SAME compatible
pair module E has canonical projections px and py. We prove
IsLocalizedModule (powers x) px and IsLocalizedModule (powers y) py.

No regularity, projectivity, finiteness, freeness, locality or chart-injectivity
premises occur. For px, localize Py at image(x): a denominator for e(1⊗u) produces
N,v with compatible pair (x^N u,v). Equality of px images gives equality in the
Py overlap, whose localization equality witness kills the difference by a power
of x. This is torsion clearing, NOT an injection assertion. The y proof uses e.symm
and the analogous localization of Px at image(y). Units give the third field.

Existing IsLocalizedModule.isBaseChange and IsBaseChange.equiv now produce
Ax⊗A E ≃Ax Px and Ay⊗A E ≃Ay Py. Exact readbacks are iso(r⊗z)=r•z.1/.2 and
iso.symm(z.1/.2)=1⊗z. Final overlap generator readback preserves ORIGINAL e:
e(r⊗Ax isoX(1⊗z))=r⊗Ay isoY(1⊗z), for every r in Axy and z in E.
This is the checked generator-form compatibility, not a separately packaged
associator/tensor-map identity.

All three named modules and independent exact-type/standard-axiom consumers pass
fixed caps. Routine explicit unit-action target, map_pow, and powers-membership
repairs are retained as rejected baselines. Unique LOCAL instance names avoid
collisions; exact canonical Module.compHom actions and literal carriers remain.

Together with M1264/M1266, finite projective patches over the specified regular
Noetherian local base yield finite-free E recovering both chart modules. This is
algebraic patch data: no arbitrary vector-bundle extraction, sheaf H0 identification,
Hopf extension or purity theorem is claimed. STOP sheaf/H0/Hopf pending assessment.
