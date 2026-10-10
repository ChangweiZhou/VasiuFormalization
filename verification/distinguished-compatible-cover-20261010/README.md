# The actual prescribed-marking pro-cover

## Checked actual pro-etale cover realization (2026-10-10)

The prescribed-marking tower now has proved finite etale surjective
transitions. Each upper square is proved cartesian using the literal
level-three fibres and the original forgetting-map composition law.
Thus transition geometry is inherited by actual base change, with no
surjectivity or geometric-comparison parameter supplied by the caller.

The invertible levels divisible by three form a nonempty directed system:
the product of two levels gives an invertible common refinement. These
actual fibres and transitions instantiate the existing finite etale tower.
The original constructed inverseLimit, its exact projections and its exact
structure map are retained. Its cone over the coefficient base is proved
to be a limit cone. Reusing the published affine-tower faithful-flatness
theorem proves that every projection is flat and surjective, and that the
full structure map is flat and surjective. This constructs genuine
VasiuProEtaleCoverData for that existing limit map.

These conclusions remove the previous full-limit flatness/surjectivity
obligations for this concrete compatible-marking construction. They do not
identify it with the independent canonical generic Shimura tower. The next
substantive comparison still needs the genuine family fine-moduli result,
compatible finite generic isomorphisms and the prescribed action/reciprocity.
Existence and descent of local Weierstrass presentations for arbitrary
elliptic families, and healthy-regular EP for the full model, remain open.
No full-limit smooth finite presentation or finite-level EP is asserted;
the corrected finite/full distinction and counterexample guards remain.
No M1 or Target M completion is claimed.

Three new source files passed focused checks under the unchanged one-thread,
6500 MB and 180-second bounds. One missing, byte-exact published faithfully-flat
limit artifact was restored; accepted auxiliary proofs were reused.
