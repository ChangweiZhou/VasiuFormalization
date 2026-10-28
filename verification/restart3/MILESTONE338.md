# M338 — Original Γ-tower coherence and actual completed middle contraction

The checked equivalences Γ(X_n) ≃ ker(d01 of the ORIGINAL projective Cech
complex modulo a^(n+1)) now commute with the ORIGINAL geometric restriction
maps and literal coefficient-quotient transitions. The proof uses the
checked termwise tower identity directly. It does not depend on the
resource-heavy full cochain-square wrapper, which remains uncertified.

For the actual fixed-weight ordered Laurent free complex, every completed
positive-middle cocycle has an explicit completed insertion boundary. The
proof transports the genuine linear h d + d h identity using native
completion maps, including additivity and composition. It does not assume
that completion commutes with cohomology or that Laurent terms are finite.
Native H0 and top residual remain separate.

Focused Lean 4.28 checks: AdicGlobalSectionsNaturalityV2 11.87 s;
CompletedMiddleContractionV1 8.54 s. Standard axioms only propext,
Classical.choice, Quot.sound. Fixed serial 180 s / 200000 heartbeats /
20000 synthesis heartbeats / 6500 MB. Exact successful bytes only.

Remaining: compatible original formal sections/completed-kernel comparison,
native top/H0 completed residual and coefficient-coordinate comparison,
canonical completion of original cohomology, projective henselian
effectivity, descended geometric connectedness and unrestricted-source
H0/Weierstrass. No formal-functions theorem, global audit/build or CI pass.
