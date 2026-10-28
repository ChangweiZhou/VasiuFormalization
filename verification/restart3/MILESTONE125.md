# M125 — Actual flat structural-unit first Čech cokernel

For the actual original family over an affine noetherian base, the first structural-unit Čech cokernel C1/range(d0) is flat. A finite affine cover with this property is produced from the original family. This cokernel is NOT H1(O): no next-differential kernel is imposed, and no finite-generation claim is made.

StructuralUnitFiniteCoefficients supplies the literal augmentation H0 assertion for every finite coefficient module, including every quotient R/I, with actual flat terms and geometric prime cases already discharged. A generic ideal-tensor chase then proves cokernel flatness: it lifts an element through tensor-surjective quotient maps, reduces a degree-zero preimage modulo I, subtracts a literal constant lift, and uses C1 flatness to recover an ideal-valued boundary. Only C1 flatness is required by that generic chase. The actual-family consumer supplies all inputs.

Successful immutable fixed-limit Lean 4.28.0 checks: StructuralUnitFiniteCoefficientsV1 (6.90 seconds), AugmentedCechCokernelFlatV2 (3.62 seconds), StructuralUnitCechCokernelFlatV1 (18.48 seconds). All printed endpoint axioms are among propext, Classical.choice, Quot.sound; sources exactly match successful candidate bytes.

This supports arbitrary structural-unit coefficients but is not a positive-divisor base-change or local-freeness theorem. Relative H1 finiteness and expected-rank finite local freeness remain open. Publication is pending approval; no remote commit is claimed.
