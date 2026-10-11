# The actual algebraic curve-duality frontier

## Checked differential inputs

For `A : AbelianSchemeCore (Spec (CommRingCat.of K))`, with `K` an arbitrary
field and `SmoothOfRelativeDimension 1 A.hom`, the original carrier now has:

- A globally nonvanishing section of the original relative differential sheaf
  (`exists_global_differential_frame`).
- A coefficient-linear equivalence between the original base section field
  and the actual pushforward differential sections
  (`globalDifferentialSectionsEquiv`), hence
  `global_differential_finrank = 1`.
- The actual tensor sheaf `(A.one.ker ^ n).toModules tensor A.hom.kaehler`
  (`negativeDifferentialTwist`). The pointwise tensor presheaf is proved to
  be a sheaf by the produced global frame, rather than replaced by a chosen
  vector space.
- Vanishing of all global sections of that tensor sheaf when `n != 0`
  (`negative_differential_twist_globalSection_eq_zero`).

The last result uses the already checked original negative-divisor vanishing.
No cohomology dimension or duality assertion is an input to these theorems.

## Required new geometric theorem

The remaining field-level input is algebraic curve Serre duality on the
actual sheaf category, at the original coefficient-field action. It must
produce, rather than assume, a natural perfect pairing identifying the dual
of the actual first cohomology of a line bundle with global sections of its
dual tensored with the original differential sheaf.

The precise classical reference is [Stacks, Section 53.4, Duality](https://stacks.math.columbia.edu/tag/0E31):
Lemma 53.4.1(5)-(6) identifies the cohomological dual and the differential
sheaf for proper smooth relative-dimension-one schemes over a field.
[Remark 53.4.3](https://stacks.math.columbia.edu/tag/0BS4) gives the invertible
sheaf formulation. These hypotheses do not require a number field,
characteristic zero, or an embedding into the complex numbers.

The formal target must be the already constructed
`Scheme.Modules.moduleDerivedSections`, i.e. `Ext` from the actual unit
module sheaf, or come with a proved coefficient-linear identification with
it. A pairing on an unrelated cohomology model is not sufficient. For
`identityDivisorModule n`, it must also identify the line-bundle dual twist
with the actual `negativeDifferentialTwist n` above. The positive divisor
was defined as the local-Hom dual of the original ideal-power module, so
this comparison requires the genuine locally free bidual/tensor map.

## Consequences still to derive

1. The original `H1(O)` is one-dimensional, using the checked differential H0.
2. The original `H1(O(n[e]))` vanishes for positive `n`, using the checked
   negative differential twist.
3. The actual principal-parts connecting map is then surjective onto `H1(O)`
   by the original derived exact sequence. Its image therefore has dimension
   one, closing the existing numerical-defect formula
   `dim H0(O(n[e])) + dim image(delta) = n + 1` at `dim H0(O(n[e])) = n`.
4. Relative local freeness, the expected ranks, higher-cohomology base change,
   and relative Riemann--Roch remain separate steps after the field result.

No listed consequence is asserted by the present checkpoint.

## Reuse boundary

The related arithmetic formalization's checked Dolbeault/Serre pairing is
analytic over complex fibres of a number-field arithmetic curve. Its
`GagaSerreDualityBridge` takes the algebraic perfect pairing and naturality
as input. Neither result produces the arbitrary-field algebraic pairing
required here. No transfer from number rings or complex fibres is assumed.
A generic Ext-presheaf wrapper or a structure containing the desired
perfect pairing would not close this mathematical gap.

M1 and Target M remain open. The full inverse limit carries EP; finite
quotients retain smooth finite-type geometry and the specified
extensible-pair extension statement, not full EP.
