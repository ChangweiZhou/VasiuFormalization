# Focused source review: SplitExactAddProduct

This is a narrow candidate review, not a repository-wide semantic audit.

- Three independent universes: A : Type uA, B : Type uB, C : Type uC.
- Native AddCommGroup structures and native AddMonoidHom / AddSubgroup types.
- Inputs are i:C→+B, r:B→+C, j:A→+B, p:B→+A, four native hom identities,
  and i.range=p.ker. No bijectivity, decomposition, inverse identity, or
  target AddEquiv is supplied as an assumption.
- The p.comp i=0 hypothesis is intentionally retained, although exactness
  also implies it. This preserves the explicit four-identity contract.
- Joint injectivity uses b−b′∈ker p=range i, chooses c with i c=b−b′,
  and uses r.comp i=id plus r b=r b′ to show c=0 and then b=b′.
- Surjectivity exhibits j a+i c and computes its two coordinates.
- The AddEquiv stores the prescribed maps directly. Its inverse fields
  invoke the proved coordinate identities; the left inverse uses the
  proved joint injectivity. No choice-based equivalence constructor is used.
- Independent consumer checks injectivity, surjectivity, native AddEquiv,
  exact forward and inverse values, both inverse fields, additivity, and
  the native toAddMonoidHom field.
- OriginalTypeConsumer fixes the full original type and universes, checks
  exact native Equiv/AddEquiv/AddMonoidHom constructor bodies by rfl,
  and checks both inverse fields and map_add'.
- Imports are only Mathlib.Algebra.Group.Subgroup.Ker and
  Mathlib.Algebra.Group.Prod. No Vasiu donor module is imported.
- This gives no actual Vasiu G-product, naturality, geometric splitting,
  Witt-coordinate comparison, or representation theorem.

Verification status: focus, named artifact, Independent, and OriginalTypeConsumer
all passed exit 0 under the fixed caps, each on the first compiler attempt.
Sources and logs are hash-verified. The universe readback confirms uA/uB/uC
in precisely the exported signature; the full native constructor-body checks
passed. Only standard propext, Classical.choice, and Quot.sound occur in the
axiom readback. Independent review and parent acceptance remain pending.
This is no actual G-product acceptance and no milestone allocation.
