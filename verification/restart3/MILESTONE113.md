# M113 — Actual base-linear Cech H0 kernel and honest finite-presentation scope

ActualCechH0Kernel defines the actual structural scalar action through p.appLE on every module-sheaf section space, the product C0/C1 modules, and the literal restriction-minus-restriction differential. Native sheaf gluing proves a base-linear equivalence from global sections to the kernel of this actual differential. Its coordinate formula is restriction of the original global section.

OriginalDivisorFiniteCechH0 specializes this result to the produced finite framed affine cover of the original identity-divisor module over an arbitrary affine base. The output retains affine intersections and flat structural coordinate rings. Neither the differential nor its kernel presentation is supplied as a hypothesis.

Separately, OriginalPositiveDivisorFinitePresentation derives finite presentation of the actual original divisor H0 on the already produced neighborhoods under the existing reduced locally noetherian hypotheses. This uses genuine proved finite generation and noetherian coordinate rings. It does not remove reducedness/noetherianity or claim flatness/local freeness.

All three immutable candidates passed fixed-limit Lean 4.28.0 checks: 180 seconds, 200000 heartbeats, 6500 MB, one worker. Printed endpoint axioms are exactly propext, Classical.choice, and Quot.sound. Sources match successful candidate bytes.

A finite affine cover does not make the Cech terms finite modules. No surjectivity of the Cech differential, arbitrary-base H0 comparison, universal finite complex, or proper cohomological finiteness is assumed or proved here. These remain distinct obligations on the relative critical path.
