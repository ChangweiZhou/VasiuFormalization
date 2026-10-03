# The actual residual quotient and its canonical generic fibre

The fixed-ring projection of the concrete integral level-three cover now has the full quotient universal property against arbitrary scheme targets. At ℤ_(p), p ≥ 5, the resulting actual quotient record has the rational fixed-ring quotient as its canonical generic fibre, with the over-base equation proved.

## Mathematical construction

The invariant/anti-invariant decomposition constructs a basis 1,C of the cover algebra over the actual invariants. An explicit inverse to the canonical tensor-to-functions map proves the residual order-two action is a torsor. The rank-two basis supplies faithful flatness, and the existing proved fpqc descent theorem supplies the all-scheme quotient universal property.

An actual equality of fixed subalgebras then identifies the invariant quotient scheme with the precise equalizer-ring carrier used by the previously published localization and generic-comparison theorems. The quotient projection is preserved. The structure morphism derived from the quotient universal property is proved equal to the actual base algebra map.

For the arithmetic application, nontriviality of the integral coordinate ring follows from its actual map to the nontrivial rational coordinate ring. Invertibility of 2 follows from primality and p ≥ 5. The existing FiniteLevelQuotient record is constructed with these facts; no quotient-property premise, finite-level extension property, or desired generic-isomorphism premise is supplied.

Key endpoints are fixedProjection_isFiniteLevelQuotient, arithmeticFixedQuotient, and arithmeticFixedQuotient_genericComparison in StandardModularResidualDeckQuotient. The accompanying residual-action leaves also prove that localization and the actual generic-fibre comparison intertwine the residual Z/2 action.

## Verification and exact extraction

Five focused modules passed with exact current recursive source and artifact hashes: IntegralDeckAction, IntegralDeckGenericAction, IntegralAdjointFiniteAlgebra, IntegralDeckTorsor, and ResidualDeckQuotient (all prefixed StandardModular). Their fourteen printed axiom closures contain only propext, Classical.choice and Quot.sound. The final consumer retains four redundant-tactic style warnings; the other four logs have no warnings.

The existing finite-algebra and torsor declarations were isolated under their existing names. The finite-algebra block is byte-for-byte unchanged. The torsor maps and all theorem statements are unchanged; its inverse proof now uses a small elementary balanced-tensor lemma and direct congruence to avoid expensive instance/definitional-equality searches. The proof passed without raising heartbeat or resource bounds.

IntegralAdjointQuotient and IntegralDeckQuotient have the corresponding exact import/block removals. Their broad rational-production remainders were not recompiled. The extraction evidence records original blocks, old/new hashes and the exact proof-only difference. This is scoped verification, not a whole-project build or GitHub CI result.

## Remaining source-level boundary

The group constructed here is the actual finite residual deck group. Identification with H₀⁺/K(3), the enlarged adelic-level generic object and its production reflex-prime base transport remain separate. The original production target is at the unquotiented principal level, and actualModularBoundary currently erases the level parameter. The new quotient cannot be inserted into that old target-generic field by relabeling it.

Hecke elements outside the relevant normalizer must change levels. The sourceComponent_smooth premise, fixed-finite P/J action fields, legacy T, source-field count, S2, K-CERT, final O, M1 and Target M boundaries remain open. The motivating finite-quotient construction is Va3 §3.4.5; the explicit coordinate formulas are the repository model.
