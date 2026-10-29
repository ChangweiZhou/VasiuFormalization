# Actual modular finite-production migration — 2026-10-29

## Checked change to live entry paths

`RequestProject/Vasiu/M1Production.lean` now imports the checked `M1FiniteTransfer` constructor, rather than the historical full-EP assembly. `RequestProject/Vasiu/StandardModularActualProduction.lean` now imports `StandardModularActualSourceFiniteProduction`, transitively the corrected finite producer. The existing public namespace `VasiuICM.StandardModularActualProduction.ActualModularProductionInput` is the corrected input type, not a compatibility alias to the old one.

Exact final checks: M1 live candidate 9.17 seconds/importer 8.21; actual live candidate 15.33/importer 14.67. Endpoint readbacks use only `propext`, `Classical.choice`, and `Quot.sound`. Fixed limits remain 180 seconds/module, 200000 maximum heartbeats, 20000 synthesis heartbeats and 6500 MB, with a single compiler lock. These are focused checks, not a repository-wide build or CI claim.

The correction separates:

- finite smooth model geometry and a finite generic-fibre identification;
- a genuine separately supplied all-level cover with extension property;
- its healthy-regularity and integral projection hypotheses;
- full generic object `C.generic` from its finite adjoint quotient, linked by an actual compatible generic projection.

No finite-level full EP, infinite-level `Smooth`, identity all-level projection or cover-to-adjoint isomorphism is manufactured. The actual generic boundary retains its checked *non-isomorphism* theorem for the cover-to-adjoint map. The toric target-to-cover isomorphism is a separate class-set calculation. The unused provisional boundary which assigned the cover object to the adjoint is no longer imported by the final actual boundary.

## Exact remaining inputs, not claimed constructions

The corrected actual input still supplies its test classes, finite base model and generic iso, finite smooth geometry, quasi-compactness and tower, actual Hodge-cover presentation, étale surjectivity, base/cover all-level EP data, cover health/integral projection and connectedness. Cover finite geometry is derived from the presentation and base geometry, not silently added as a further caller premise.

`ofSourceFaithful` derives the finite base side from an explicitly supplied `FullPrimeToPSourceConclusion` and `SourceFaithfulFiniteLevelTransferData`. It does not construct that source conclusion, its tower or its extension property. A value of `HealthyRegularTestClass` is still a caller-supplied predicate/package; this migration does not identify it with Vasiu's full healthy-regular class. The historical `smoothTestClass` tags in generic carrier helpers are preserved only as tags and are retagged in corrected production. No inference from smooth tests to the full healthy-regular extension theorem is used.

## Removed APIs and historical consumers

Original live sources are preserved byte-for-byte as text provenance with hashes in the milestone packet. Uncompiled Legacy Lean candidates are excluded. The old M1 assembly APIs and old actual input are intentionally no longer exported; there are no backward aliases which reintroduce their invalid obligations.

The focused review identified 32 historical downstream consumers needing separate migration or quarantine. Their enumeration is preserved in `LIVE_ENTRY_IMPACT_V7.txt` alongside the packet. This change does **not** certify them or claim whole-repository compatibility. In particular, negative obstruction theorems about old input types must not be silently retargeted to the corrected input. Same-path replacements are checked; full downstream migration remains open.

The public `TargetMSourceFaithful` entry was checked for *source import reachability only*: its closed 22-module graph does not reach these 32 modular historical consumers or the old M1/ActualProduction entries. This is not a new compiler check or a construction theorem for the public specification.

## Relation to the hostile audit and remaining mathematical work

The finite/full-level objection is useful and is addressed here in the actual two live entry types, with the historical-consumer limit above. Earlier locally checked work supplies native group-law compatibility, actual full level-three basis transport, marked-family descent and original-family isomorphism-class naturality. Those geometric results do not by themselves construct the full prime-to-p source or establish canonical analytic/Shimura identification.

The canonical analytic comparison and the distinction between the geometric swap action and the legacy deck convention remain separate. The corrected K0/two-stage quotient route is unchanged; no reflex-field connectedness shortcut is introduced. Actual source/tower construction, retained modular production/Hecke comparison inputs, and the full healthy-regular extension theorem remain open work. Interface migration is not counted as construction of these missing geometric inputs.

## Durability

This packet is checked and independently cached locally. Remote publication remains blocked pending fresh exact-destination approval; the last verified remote is M401. Pending local milestones must not be described as pushed. No publication retry, force push, new branch, compiled artifact or unfinished proof candidate is authorized by this note.

### Subsequent focused consumer repair (M506)

Two of the reviewed historical paths now have checked, genuinely corrected live replacements. `StandardModularActualProductionProjection` retains its exact generic projection helper block and specializes it to corrected `M.transferData`; it no longer exports the historical full-to-finite identification/component-wiring tail. `StandardModularActualProductionIndex` retains finite cover surjectivity and derives flatness/surjectivity of the actual supplied full base and cover objects using their pro-étale projections. It does not claim full smoothness or construct a selected-component faithful-flatness package.

The old Index assertions identifying arbitrary test classes with `smoothTestClass`, identity compact-quotient assembly and finite-EP producer are not re-exported. Original sources and explicit removal lists are preserved. This addresses useful geometry on these two paths; it does not certify the other historical consumers or replace the missing normal-clopen-extension, connected-component and canonical-comparison arguments. A combined import probe of the two primary live entry paths also passed with standard endpoint axioms.

### Third focused consumer and N clarification (M509)

`StandardModularVa3AmbientQuasiCompact` now retains the actual finite-base-change theorem and derives it directly from the corrected input's existing quasi-compactness field. Its two descended-component endpoints are intentionally excluded pending genuine component/descent data.

The phrase “missing normal-clopen-extension arguments” above refers to the actual consumer join, not absence of a geometric proof. Focused source review finds a general grouping theorem for locally noetherian domain-stalk sources with dense open generic fibre, plus separate DVR openness and flatness-to-density results. The supplied `HealthyRegularTestClass` has no implication to those geometric hypotheses or open stability. Supplying its actual healthy semantics and the separate Faltings extension law remains open; no equality to the smooth test class is inferred.
