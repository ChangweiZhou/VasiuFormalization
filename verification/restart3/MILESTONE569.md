# M569 — correct the adjoint-candidate source claims

Checked locally; publication blocked pending fresh approval; remote remains M401.

Documentation-only replacement of StandardModularAdjointGenericObject. The
previous module header and definition comments incorrectly presented the
constructed deck-invariant quotient as the proved canonical adjoint model at
the image level, claimed that central passage forgets exactly the Weil-pairing
components, and invoked the coincident order of the SL2→PGL2 kernel.

The corrected comments identify the actual result: a finite invariant-ring
quotient, its universal property, and non-isomorphism. Historical names remain
for compatibility. Identification with the actual adjoint Shimura model needs
its Hodge-domain bridge, uniformization, and actual projection square. Those
are not supplied by the datum token or wrapper. Non-isomorphism alone neither
proves complex-point noninjectivity nor contradicts M568's scoped result.

All definitions and proof bodies are unchanged. Original bytes and provenance
are retained; noncomment source text equality was checked. Final candidate V2
27.34s, importer receipt attached, six standard-axiom readbacks. Fixed
180s/200000 heartbeats/synth 20000/6500 MB, sole compiler. This corrects claims,
not the semantic candidate model or the remaining consumer obligations.
