# Anthropic proof extraction provenance

All donor files are pinned to anthropics/fermats-last-theorem commit
6e837e75355538c7f80bab5b956861e86c4eacc2 (2026-09-24), under Apache-2.0.
The unmodified upstream LICENSE, NOTICE and complete per-file attribution
are retained beside this file as LICENSE, NOTICE, and UPSTREAM_ATTRIBUTION.md.
No upstream file listed below is assigned an additional third-party notice
in that upstream per-file attribution.

Prepared and checked 2026-10-09. These are source ports for Lean 4.28.0
from donor Lean 4.33.1. All ten Lean modules in ISOGENY_SLICE.md passed the
coordinated Lean runner. The four accepted check tags are recorded there.

- ../AnthropicRelativeGroupLaw.lean extracts SchemeHomOver from
  Definitions/Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier.lean;
  Definitions/Def_AlgebraicGeometry_RelativeGroupLaw.lean through the end
  of namespace RelativeGroupLaw; and AbelianSchemePropertyBundle from
  Definitions/Def_JacJ1Iface.lean. Unrelated Neron and Picard interfaces,
  the trivial-group examples and the final comparison example are omitted.
  Imports are narrowed to smooth/proper scheme morphisms and cartesian
  group objects. Original names and retained proof bodies are unchanged.
- ../AnthropicRelativeGroupLawKernel.lean retains all definitions and proofs
  from Definitions/Def_GoodReductionJacobian_RelativeGroupLawKernel.lean,
  replacing the interface import.
- ../AnthropicRelativeGroupLawSquareZero.lean adapts
  P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit.lean.
  P2M namespace/export commands are removed, the actual root mathematical
  namespaces are retained, and original helper declarations are made public.
  The mathematical proof bodies and field/unit hypotheses are preserved.
- ../AnthropicFormallyUnramifiedCompat.lean contains the proof from
  P2M/Sol/S_AlgebraicGeometry_LocallyQuasiFinite_of_formallyUnramified_of_locallyOfFiniteType.lean,
  with its theorem name replacing the P2M solution wrapper. It also extracts
  FormallyUnramified.of_hom_ext from Mathlib v4.33.0, commit
  db584cd6d46c92f209a44c0f1c829460d327499d,
  Mathlib/AlgebraicGeometry/Morphisms/FormallyUnramified.lean.
  That source is Copyright (c) 2025 Andrew Yang, authors Andrew Yang,
  Apache-2.0; its notice is reproduced in the port.
- ../../Crystalline/AnthropicRelativeGroupLawBridge.lean and
  ../../Vasiu/StandardModularUniversalIsogenyInput.lean are new adapters
  to the existing Vasiu group object and universal curve, not imported
  donor proofs.

The new adapters retain the original universal carrier and stronger
arbitrary-ring projective group law. They do not use the donor's historical
Weierstrass group constructor or assume the desired isogeny theorem.

Additional extracted modules in this slice:

- ../AnthropicMultiplicationQuasiFiniteField.lean retains the proofs from
  P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_formallyUnramified_schemeNsmul_of_forall_sqZero.lean
  and P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_locallyQuasiFinite_schemeNsmul_of_isUnit.lean.
  Imports and P2M wrapper theorem names are replaced; hypotheses are unchanged.
  The group identity mul_inv_cancel is qualified with _root_ to avoid the
  donor namespace's similarly named relative-group-law identity.
- ../AnthropicRelativeGroupLawFibre.lean retains definitions and proofs from
  Definitions/Def_AlgebraicGeometry_SchemeFibreEndo.lean,
  Definitions/Def_GoodReductionJacobian_RelativeGroupLawFibre.lean,
  P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_fibre_schemeNsmul_eq_schemeFibreEndo.lean,
  P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_fibre_mul_comm.lean, and
  P2M/Sol/S_AlgebraicGeometry_locallyQuasiFinite_of_forall_locallyQuasiFinite_schemeFibreEndo.lean.
  Imports are narrowed and P2M wrapper namespaces are removed.
- ../../Crystalline/InvertibleMultiplicationQuasiFinite.lean adapts the
  local-quasi-finiteness block and properness/finiteness block from
  P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul_of_isUnit.lean.
  It applies them through the proved intrinsic multiplier equality. Its
  hypotheses retain everything used in those blocks: finite type, a
  commutative group law, a unit multiplier, and properness for finiteness.
  Noetherianity and smooth connected fibres belong to the donor's subsequent
  flatness block, which is not included or asserted by this local result.
- ../../Vasiu/StandardModularUniversalMultiplicationFinite.lean is a new
  specialization of that result to the actual constructed universal curve.


