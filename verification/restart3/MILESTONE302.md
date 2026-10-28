# M302 — Actual kernel and image cohomology finite by bounded syzygy induction

Predecessor: M301, aaa880d016f171f94e100acc2f7507c37952f999.

For every homogeneous finite polynomial matrix over noetherian R, with positive coordinate count, the native homology of its ACTUAL ordered fixed-weight kernel complex is finite in every degree and integer weight. The proof constructs finite homogeneous predecessors and inducts on N-q, using the checked native short-exact rows and vanishing of ordered terms above the cover bound. No kernel is assumed free, and no finite free resolution is assumed or asserted.

The literal range of the SAME matrix on each ordered term forms an actual image cochain complex. Its actual kernel-to-free-to-image sequence is native short exact, yielding finite native image homology in every degree.

The literal Unit-coordinate localized augmentation matrix is also identified with the existing scalar fixed-weight augmentation through a constructed R-linear equivalence; the identification is not an input premise.

Exact successful checks: OrderedLaurentKernelHomologyFiniteV2 (4.72s), OrderedLaurentImageCochainV1 (36.55s), OrderedLaurentImageHomologyFiniteV1 (5.55s), PartialLaurentUnitAugmentationComparisonV1 (3.05s). Printed axioms only propext, Classical.choice, Quot.sound; unchanged fixed caps.

Open: initial image-to-rank-one-to-original-quotient native short exact row; original closed-subscheme global-section finiteness; general proper coherence; descended geometric connectedness; unrestricted-source relative H0/Weierstrass. No global audit/build or completed proper/coherent finiteness assertion.
