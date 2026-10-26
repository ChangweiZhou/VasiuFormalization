# Rebuilt milestone 51 — finite-jet algebra without discarding branches

Five focused kernels now check at unchanged limits:

- Whole finite-free polynomial-algebra quotients by monic polynomials (in particular X^(N+1)) are genuinely Artinian. No reduction or branch choice is used.
- Differentiation sends (X^(N+1)) into (X^N), in arbitrary characteristic. This does not assert that differentiation is an endomorphism of a fixed truncated quotient.
- The literal matrix contraction sum Aij·derivative(Bji) modulo X^N depends on A modulo X^N and B modulo X^(N+1).
- Quotient of the actual prime localization is canonically the prime localization of the actual quotient, with the original quotient/algebra-map formula.
- A selected Artinian idempotent factor is canonically the actual localization at its maximal ideal, preserving original elements. Nilpotents and complementary branches are not silently discarded.

All five probe and named checks passed, with printed axioms restricted to propext, Classical.choice and Quot.sound. These are finite-precision algebra prerequisites. They do NOT yet identify the geometric identity factor with the original Taylor jets, prove differential trace compatibility for that factor, or equate the original obstruction trace with the local weighted residue. No completeness, perfectness, reducedness, arbitrary localization finiteness or supplied factor-comparison hypothesis is introduced.
