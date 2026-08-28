# Raw tensor action boundary audit

This audit concerns Lemma `lem:tangent`, Proposition `prop:lie-recovery`, and Proposition `prop:completed-local` in `Vasiu_integral_models_streamlined.tex`.

## Genuinely proved

Lean proves:

- the mixed-tensor carriers and their bidegree/total-degree bookkeeping;
- combination of indexed linear equations into a simultaneous equation;
- the earlier quotient calculation after assuming a prequotient kernel;
- the tangent, cotangent, and completed-local downstream pipeline;
- in the new preferred interface, the quotient-by-parabolic-variation linear algebra deriving that prequotient/kernel conclusion from a raw action.

## Still assumed

The current formal boundary still takes as geometric input:

- the raw infinitesimal action attached to each actual tensor;
- the identification of the tensor stabilizer with the intended integral `TensorLie`/`𝔤`;
- that the Hodge-locus tangent is the zero locus of the quotient tensor equations;
- Kodaira–Spencer injectivity;
- construction of the transverse slice and `theta`;
- integral reductivity of the tensor stabilizer.

`derivedTensorFamily` packages supplied bidegree-`(2,2)` tensors. It does **not** construct the projector, Killing form, or inverse Killing form.

`explicit_family_admissible_for_hodge` still assumes geometric integral reductivity and self-duality and proves only the concrete degree/admissibility assembly.

Accordingly, the mixed-tensor degree modules do not prove that the supplied tensors are `G`-fixed, that the projector is the actual projector onto the integral Lie algebra, that `B` and `B*` are inverse perfect Killing tensors, that toric endomorphisms are actual weight-space idempotents, that the common infinitesimal stabilizer is the desired `𝔤`, or that the schematic stabilizer is reductive. Those modules provide carriers and arithmetic support, not completion of Proposition `prop:lie-recovery`.
