# M331 — Canonical original chart quotient readback and native H0 free module

The actual Laurent-chart coefficient-module quotient equivalence for the
ORIGINAL geometric thickening now reads back precisely the canonical
original ideal-inclusion quotient-factor map. The proof retains the literal
underlying image-chart ring map and changes only its scalar proof, avoiding
an opaque transport of the entire equivalence. No ideal-sum formula,
flatness, or finite generation of Laurent terms is assumed.

Native H0 of the free ordered Laurent complex is finite free for positive
N. The N=1 branch is handled as the actual sole-chart kernel with zero next
differential; N>1 uses the honest augmentation equivalence. The augmented
top quotient is not substituted for native H0 at N=1.

Native coefficient completion is packaged as a ModuleCat functor targeting
the completed coefficient ring. Its prolongation to cochain complexes has
literal coordinate differential readback, and a degreewise completed
injective/exact/surjective row gives native short exactness. This receiver
does not assert that completion commutes with cohomology.

Focused Lean 4.28 checks: NativeH0V1 4.67 s; LaurentModuleComparisonMkV6
16.90 s; CompletionCochainFunctorV3 4.28 s. Standard axioms only propext,
Classical.choice, Quot.sound. Fixed serialized 180 s / 200000 heartbeats /
20000 synthesis heartbeats / 6500 MB. Exact successful bytes only. An
interrupted earlier candidate with no receipt is explicitly not certified.

Remaining: native original projective quotient-complex comparison/tower
coherence, original completed native SES application, actual cohomology and
completion comparison, projective henselian effectivity, descended geometric
connectedness and unrestricted-source H0/Weierstrass. No global build/audit
or CI pass is claimed.
