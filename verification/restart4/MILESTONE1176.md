# M1176: actual DVR separation and arbitrary affine descent

Normal Noetherian domains: every fraction outside the original ring is separated by an actual prime localization that is a DVR. The proof constructs an associated denominator prime, uses normality and a determinant trick to prove its localized maximal ideal principal, and proves the original fraction remains outside. Clearing by a power of t forces this obstruction prime to contain t. No height-one or DVR-existence premise replaces the proof.

For arbitrary B, including infinite full coordinate algebras, compatible actual maximal-local ring maps descend uniquely to A from B -> S when A -> S is injective. Coordinatewise membership detection avoids requiring finitely many generators or Noetherian affine charts. An over-ground AlgHom version preserves exact structural maps by injectivity.

All six exact source hashes have successful fixed-cap Lean4.28 probes with only standard axioms. Five necessary importers checked; over-ground AlgHom endpoint is probe-only. No new donor, target change, or axioms. This does not yet produce the actual full-model EP: restoration of its DVR-point leaf and local/fraction comparison adapters remain. Genuine abelian-scheme healthiness remains a separate open requirement. Existing polymorphic test-class boundary is unchanged; no claim of globally Noetherian full model, Smooth/LFP, or completed M1/Target M.

Logical predecessor M1175 formal supplement. Remote remains M1155; GitHub publication separately blocked. Failed probes excluded.
