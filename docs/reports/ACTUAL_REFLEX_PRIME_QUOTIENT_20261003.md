# Actual reflex-prime fixed quotient and its generic comparison

This round constructs the explicit fixed-algebra candidate over the actual modular reflex-prime generic base, proves its scheme-valued complex uniformization with the actual projection formula, and identifies it with the generic fibre of the concrete integral quotient transported to the original basePrime local ring. This is an algebraic generic-fibre comparison for the constructed candidate. Identification with a canonical Shimura scheme or the old production boundary, and the final integral canonical model conclusion, remain open.

## Actual arithmetic and scheme constructions

StandardModularRepresentedHodgeSchemePoints constructs Frac(w.localRing) ≃ Q for an actual prime w of the already computed modular reflex field. It uses the existing local fraction-field equivalence, the fraction field of the ring of integers, and the proved computed-reflex-field equality. The fixed carrier is Spec of the actual rational invariant algebra. Its structure morphism and complex base point use that constructed field map.

The resulting AlgebraicComplexUniformization is constructed from the proved represented-orbit adelic quotient. The arithmetic structure triangle is checked. The representative scheme map is exactly Spec of the D-to-S marked classifier followed by the actual invariant quotient projection. The healthy-regular test class is an explicit parameter of the arithmetic base only; no scheme, desired comparison, healthiness result or extension property is supplied.

StandardModularReflexPrimeBase retains the existing names ratReflexRingEquiv, basePrime and modularBasePrimeRingEquiv. The prime is still the contraction of (p) through the actual ring-of-integers equivalence, and its local ring is identified with Z_(p) by the original localization construction. A checked proof-independence theorem preserves the equality transport.

StandardModularReflexPrimeQuotient transports the actual integral fixed-algebra structure morphism along Spec(modularBasePrimeRingEquiv), obtaining an integral scheme over the original basePrime.localRing. It proves that the induced fraction-field map is exactly the map used in the scheme-point constructor. Pasting the actual arithmetic and localization pullback squares constructs its generic-fibre isomorphism to the fixed-algebra candidate, over the exact arithmetic generic base. Both generic-fibre projections are identified, and the base-changed integral quotient projection agrees with the actual rational invariant projection.

## Focused checks and extraction limits

The three new leaves passed focused Lean 4.28.0 checks, with ten printed closures containing only propext, Classical.choice and Quot.sound. The accepted logs have no warnings. Source, recursive project-input and artifact hashes were matched before freezing. No new existing dependency build or full repository build was run; no CI result is claimed.

The extraction preserves the original declaration names and all old imports in their original order. ratReflexRingEquiv is moved byte for byte. basePrime's displayed result type changes from boundary.reflexField .adjoint to its definitionally equal computed field. Two equality-proof references are replaced by the same underlying computed-reflex-field theorem. The old boundary/reflexField definitions and reflexField_eq_rat proof body are unchanged. The inherited noncomputable context is retained. Exact before/after block hashes and text are in extraction-evidence.json; immutable complete before/after source copies are retained privately.

ModularCurveLiteralSemantics and StandardModularIntegralComponentTorsor import/re-export the new leaf and retain all remaining declarations unchanged. These two broad consumers have NOT been recompiled after the mechanical extraction; their existing missing dependency cones contain 47 and 50 modules. The actual new reflex-prime quotient consumer passed against the extracted API. These focused checks do not claim validation of either broad module.

## Remaining production boundary

The old actualModularBoundary still ignores its group and level arguments when selecting its generic object. At the enlarged target level it therefore returns the old product-level carrier. It cannot receive this nontrivial quotient by a relabeling or assumed isomorphism. A genuine level-sensitive production constructor, canonical-model certification, general-base moduli representability, required Hecke/reciprocity obligations, and the source-faithful integral-output integration remain separate.

The new arithmetic square proves an actual generic-fibre isomorphism for the fixed candidate, not its identification with an independently supplied canonical model. No finite-level extension property, healthiness, legacy smoothness/action repair, source-input count, gate, final O, M1, or Target M closure is claimed.
