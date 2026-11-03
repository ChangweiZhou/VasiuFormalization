# M1266 — finite free compatible-pair module over a regular local surface

For any commutative A and arbitrary A-module M, an M-regular pair x,y and an ideal
I=span{x,y} give injectivity of EXACT I.subtype.rTensor M : I⊗M→A⊗M.
Tensor induction gives z=xi⊗a+yi⊗b; the kernel equation gives xa+yb=0.
M1257 supplies a=-yc,b=xc, and tensor balancing proves z=0. No flatness, freeness,
finiteness or local/Noetherian assumption on this generic module is used.

For the SAME literal compatible-pair E of finite projective modules Px over Away x
and Py over Away y, with the actual generic overlap equivalence e, assume A is
Noetherian local, x,y is an A-regular pair and maximalIdeal A=span{x,y}.
M1264 produces finite E; Noetherianity gives finite presentation. M1265 gives
regularity of x,y on E. The new exact tensor injection feeds Mathlib's existing
Module.free_of_maximalIdeal_rTensor_injective, proving Module.Free A E.
No finite/free E premise or free-chart hypothesis is supplied. No Ax→Axy injection.

Two new named modules and a necessary revised M1265 module passed named export and
independent exact-type/standard-axiom checks. The M1265 revision changes ONLY names
of four LOCAL instances to unique names, preserving their types/bodies and the
entire theorem block byte-for-byte. This repairs a generated-name import collision
with TwoOpenPatchCoordinates; it does not change any action or add global instances.
The old frozen M1265 packet is unchanged. Supersession map and old receipts retained.
Routine tensor-balance syntax/API failures and failed import baseline are rejected.

This proves finite freeness of the algebraically defined E, NOT chart-localization
recovery or identification with arbitrary vector-bundle H0. No sheaf/Hopf/finite-flat
extension or Breuil/p-divisible/abelian purity theorem is claimed. STOP those gates.
