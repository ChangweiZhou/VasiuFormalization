# M305 — Original projective closed-subscheme global sections are finite

For a commutative noetherian ring R, N > 0, and any ideal-sheaf data I on
Proj(MvPolynomial(Fin N,R)), `projectiveIdealGlobalSections_finite` proves
Module.Finite R Γ(I.subscheme,⊤) using the ORIGINAL structural sectionsAlgebra.
No reducedness, supplied homogeneous presentation, or finiteness premise is used.

The actual initial image/free/quotient cochain short exact sequence is checked.
Its common finite homogeneous presentation is produced from I. Bounded syzygy
induction and the native homology sequence yield finite actual quotient homology;
the H0-kernel and actual injective structural global-section map finish the proof.

Also checked: arbitrary-index actual homogeneous Away coordinate ratios and
structural constants generate the chart ring (surjective polynomial evaluation).
This is a local algebra ingredient, NOT a Segre morphism or projectivity theorem.

Checks: InitialShortExactV3 5.70s; QuotientHomologyFiniteV1 6.58s;
GlobalSectionsFiniteV2 8.39s; PolynomialCoordinateAwayGenerationV1 7.13s.
All exact checks use Lean 4.28, 180 seconds, 200000 heartbeats, synth 20000,
6500 MB, one compiler. Printed axioms only propext, Classical.choice, Quot.sound.
Failed earlier candidates are excluded.

Remaining: arbitrary proper-scheme coherence; the actual Chow finite-product
ambient comparison with a single polynomial Proj; descended geometric
connectedness; unrestricted-source relative H0 and Weierstrass endpoint.
No global audit/build or CI pass is claimed.
