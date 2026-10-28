# M123 — Actual structural constants over nonreduced noetherian bases

The original structural map A.hom.appTop is bijective on every affine noetherian base, with NO reducedness hypothesis. Smooth relative dimension one is retained for the produced original finite affine cover. The theorem concerns the literal original family and original structural map.

StructuralUnitCechFlat proves the actual unit-section C0 and C1 modules flat, using smooth affine coefficient rings, affine intersections, and finite dependent sums. It also proves that the literal unit vector is a cycle. StructuralUnitPrimeQuotient supplies the actual prime-quotient scheme, its reduced/noetherian instances, the actual tensor Čech comparison, and exact ΓSpec coefficient transport; it does not require the quotient map to be flat. Native prime-module dévissage at N=Γ(S,top), the tensor-unit equivalence, and native sheaf gluing then produce global structural surjectivity. The actual identity section supplies injectivity.

Successful fixed-limit Lean 4.28.0 checks: StructuralUnitCechFlatV3 (9.46 seconds, one harmless unused-section-variable warning), StructuralUnitPrimeQuotientV3 (9.55 seconds), AbelianSchemeNoetherianGlobalSectionsV1 (7.64 seconds). All endpoint axiom sets contain only propext, Classical.choice, Quot.sound. Promoted sources exactly match successful candidates.

No proper-cohomology finiteness, H1(O)=0, arbitrary pushforward base change, or finite locally free conclusion is assumed. This removes the reducedness obstruction for noetherian structural constants. Finite divisor sections are the next consumer; arbitrary nonnoetherian bases and positive-divisor finite local freeness/nonflat H0 base change remain open. Publication remains pending approval; no remote commit is claimed.
