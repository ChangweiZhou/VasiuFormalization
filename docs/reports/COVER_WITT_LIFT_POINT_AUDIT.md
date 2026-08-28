# Cover-valued Witt lift audit

The primitive lift-to-cover datum is the `V`-algebra map `B →ₐ[V] V` together
with proof that its restriction along `A → B` is the given Witt point `A →ₐ[V]
V`.  The chosen branch is derived as the contraction of the closed DVR ideal
`(π)`.  Primality, containment of the uniformizer, and lying-over are theorems,
not stored fields.  The map from the localization of `B` at this branch to `V`
is likewise derived by the universal property of localization.

`WittLiftToCoverData` now starts with this actual cover lift.  It does not store
a chosen prime, primality proof, or lying-over equality.  The completed local
base and tower remain a separate geometric construction obligation: an actual
cover-valued point alone does not construct a completion, its raw two-group
stage system, or the selected-factor comparison.

The finite-level tower supplier is restricted to Witt points accompanied by an
actual reduction-spectrum point witnessing membership in the canonical Witt
reduction set used by density.
