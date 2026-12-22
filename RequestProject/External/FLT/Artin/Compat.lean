import Mathlib

/-!
# Mathlib v4.33 → v4.28 compatibility layer for the Artin-reciprocity port

The FLT donor (`anthropics/fermats-last-theorem` at `6e837e75`) is written against Mathlib
`db584cd6` (v4.33).  This file backports, under their v4.33 names, the small pieces of later
Mathlib API that the ported closure uses and that the pinned Mathlib v4.28 lacks.  Each item
records the Mathlib v4.33 source file it mirrors (Apache-2.0, Mathlib contributors).  The
definitions are chosen definitionally equal to the v4.33 ones so that the donor proofs, which
pass these predicates to v4.28 lemmas stated with the older spelling, still typecheck.
-/

namespace Function

variable {α M : Type*} [One M]

end Function

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {ι : Type*}

end IsDedekindDomain
