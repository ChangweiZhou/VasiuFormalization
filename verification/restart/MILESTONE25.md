# Rebuilt Vasiu milestone 25 — regular finite-free differential trace

Parent remote milestone: 6247a3701c292aaf9b9910709c7b720277d675e7.

The finite-free matrix construction now gives a genuine regular differential map Ω[B/K] → Ω[P/K], P-linear, for a supplied basis of the WHOLE finite-free P-algebra B. It needs no separability or branch-localization hypothesis. Its exact formula on b·dc is the finite scalar-matrix contraction Σᵢⱼ M(b)ᵢⱼ·d(M(c)ⱼᵢ). Differential entries live in a module, never an artificial ring.

The construction proves Leibniz in the coinduced module Hom_P(B,Ω[P/K]), with the genuine B action by precomposition with multiplication; the universal differential map followed by evaluation at one gives the claimed P-linear map. The coinduced action generalizes the attributed durable Codifferent donor; provenance remains in the source.

A separate exact lemma proves that multiplication matrices of the actual fraction-field extension of a whole-chart basis are the coefficientwise scalar extension of the original matrices. This uses the previously checked literal generic basis and its coordinate formula, not a supplied matrix-identification premise.

All four named files have focused Lean 4.28 checks under fixed 200000/20000 heartbeat limits and one job. Printed axioms are contained in propext, Classical.choice, Quot.sound. Harmless unused-section and unused-simp warnings in the finite-sum kernel are retained. This is not a repository-wide or CI pass.

Remaining: compare the regular matrix trace with the canonical generic field differential trace, attach the actual original affine section maps, and glue. No generic comparison, globally glued trace, residue identity, or Mittag–Leffler converse is claimed here.
