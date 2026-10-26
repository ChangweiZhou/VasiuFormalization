# Rebuilt milestone 09: actual projective line and exact local-lift class

This is newly rebuilt and checked work, not restoration of the lost 415-source package.

- `ProjectiveLineModel`: universe-polymorphic actual Proj projective line, proper structure morphism, polynomial chart equivalence and literal coordinate/constants. Narrow exact donor prefixes and original commit/blob/SHA attribution are retained in the source header.
- `ProjectiveLineGenericParameter`: constructs the actual chart morphism `[1:t]` for the supplied element t, proves its coordinate is exactly t and its structural map is the original algebra map. No replacement parameter or supplied morphism premise.
- `MayerVietorisLocalLiftClass`: actual native Mayer–Vietoris first-minus-second overlap class equals the native short-exact-sequence connecting class for given local lifts and overlap equation. This intermediate still takes that overlap witness explicitly; it assumes no affine acyclicity.

All three named final modules passed focused Lean 4.28 checks at fixed 200000/20000 heartbeat caps, one worker, with printed axioms only propext, Classical.choice, Quot.sound. Individual exact source hashes, commands and logs accompany this note. Harmless unused-simp warnings in the MV proof are preserved.

Remaining: derive overlap witness from local lifts; compose supplied generic parameter with checked proper-target extension; prove nonconstancy/finite fibres for the actual original parameter. No finite projective-line morphism, trace/residue theorem, or full Vasiu endpoint is claimed here. No global build or CI result is asserted.
