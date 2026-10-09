# Surjectivity of the original full-level inverse limit

The existing literal `Spec (colim chosen representing rings)` now surjects onto each original finite invertible level. When the directed level index is nonempty, its existing arithmetic structure map is also surjective. Over a nontrivial original coefficient ring, the limit scheme is nonempty and the actual chosen colimit ring is nontrivial.

The generic proof applies Mathlib's nonemptiness theorem for cofiltered limits of nonempty quasicompact schemes with affine transitions to the residue-field fibres over a fixed level. The cofinal diagram over that level identifies its limit with the actual projection fibre. Existing surjectivity of the genuine section-scaling transitions supplies nonemptiness of every fibre in this diagram.

The weaker limit-nonemptiness theorem only needs nonempty finite levels; it does not need transition surjectivity or a nonempty index. Surjectivity of the arithmetic structure map uses a nonempty index explicitly. No global full-level basis or global section of a level-forgetting map is asserted.

These results concern the existing representing packages, their genuine maps, and their original categorical limit. No replacement limit or assumed nonemptiness is introduced. The separate canonical-model and healthy-regular extension obligations remain open.

Both new Lean 4.28.0 producers passed their first ordinary bounded compiler check. The manifest records their source hashes and successful logs; accepted algebra and geometry were reused.
