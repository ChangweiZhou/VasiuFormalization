# Identity differential frames and canonical affine comparison

Six exact new proof sources are checked, with eight distinct axiom reports
containing only propext, Classical.choice and Quot.sound.

The actual geometric result is
GoodReductionJacobian.RelativeGroupLaw.exists_identityDifferentialLocalFrame.
For a smooth relative-dimension-one original group morphism over Spec R and
any base point s, it constructs a neighbourhood U and a frame of the actual
identity differential sheaf on U. R is any commutative ring. The frame is
pulled back from an actual smooth Kähler basis at the original identity;
neither a field assumption nor a frame or trivialization is supplied.

The actual affine-chart source constructs the original fromSpec points and
their refinement, then specializes the published canonical identity comparison
to pullbacks of two fixed sheaves on the original carrier. Naturality of that
comparison and the global carrier isomorphism remain separate consumers.

The supporting generic proofs construct module-sheaf isomorphisms from
compatible linear isomorphisms on the affine basis, derive the canonical
pullback-square endpoint transports from Mathlib's module pseudofunctor, and
prove the small diagram-normalization lemma used by the pending attachment.
The generic descent hypothesis is not advertised as constructed group geometry.

All six source hashes match the exact exit-zero receipts in source-manifest.json.
Only the endpoint-coherence source has an ordinary unused-simp lint. No
proof-hole warning or sorryAx report is accepted. Failed drafts and unaccepted
downstream sources are excluded from this checkpoint.

Twenty-three missing published Kähler/translation artifacts were materialized
once from byte-exact Git blobs solely for these consumers. Six already present
group artifacts were skipped. Their exact hashes, receipts and logs are in
published-input-restoration.json. No global audit or broad build was run,
and all runtime limits stayed unchanged.

The original carrier differential comparison and its frame on the full inverse
image of a base neighbourhood are still being verified. Even that attachment
will not supply the proper-relative Riemann-Roch/base-change result for powers
of the actual identity divisor, or local Weierstrass presentation existence.
M1 and Target M remain incomplete; finite quotients retain smooth finite-type
geometry and full EP belongs to the inverse limit.
