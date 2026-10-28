# M121 — Literal tensor-augmentation H0 prime dévissage

The augmentation is the literal map n ↦ c tensor n into C0 tensor N. When C0 and C1 are flat and δc=0, injectivity and H0 exactness of this augmentation are stable under short exact coefficient sequences. The proof uses actual tensor exactness and injectivity; it does not assume H1 vanishing or surjectivity of δ.

The zero case, coefficient-equivalence transport, and native noetherian prime-module induction then prove the assertion for every finite coefficient module once it is proved for every prime quotient. The geometric prime cases remain explicit inputs, not hidden assumptions or claimed results.

AugmentedCechCoefficientExtensionV4 and AugmentedCechNoetherianDevissageV1 passed fixed Lean 4.28.0 limits (180 seconds, 200000 heartbeats, 6500 MB, one worker). All printed axioms are among propext, Classical.choice, Quot.sound. The exact two missing native imports AssociatedPrime.Basic and AssociatedPrime.Finiteness were built under those same limits; receipts are included, binaries are not.

This milestone is the algebraic dévissage step, not yet nonreduced-base structural constants or relative finiteness. The actual prime-case Čech/ΓSpec scalar comparison is still required. Arbitrary nonflat H0 base change and finite local freeness remain open. Publication is pending approval; no remote commit is claimed.
