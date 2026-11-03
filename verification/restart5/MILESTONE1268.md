# M1268 — native finite-flat-LFP affine coordinate modules

For g:D→T with IsFinite, Flat and LocallyOfFinitePresentation, and U:T.affineOpens,
the literal coordinate module Γ(D,g⁻¹U) over Γ(T,U), using ONLY
(g.app U).hom.toAlgebra, is finite, finitely presented and projective.

Affineness of U is explicit, and its preimage is affine because g is finite.
The proof exposes the existing checked AnthropicFiniteFlatContent subproof:
finite_app, flat_appLE, finitePresentation_appLE, module finite presentation from
finite algebra+algebra finite presentation, then flat+FP projectivity.
All three morphism hypotheses remain. No Noetherianity, closed immersion, content
condition, global extension, or finite/free module premise is assumed.

Attribution: extracted/adapted from RequestProject/Reuse/AnthropicFiniteFlatContent,
Copyright2026 Anthropic,PBC, Apache-2.0; original upstream commit and exact donor hash
are in M1268_DONOR_PROVENANCE.json. Existing LICENSE/NOTICE remain applicable.

One named module and independent exact-type/standard-axiom consumer passed first
attempt at unchanged caps; independent source review confirms literal actions.
This is not arbitrary-vectorbundle affine projectivity. Actual punctured-base chart
localization/transition construction and H0↔E adapters remain next. No H0/sheaf/Hopf
extension or purity is claimed. STOP until that adapter assessment is approved.
