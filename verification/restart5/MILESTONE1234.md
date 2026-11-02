# M1234 — native transition preserves actual local group operations

The same original A, actual finite stage/common refinement, product localizations, scalar swap and native transition are retained. The source group is the actual patch-a group base-changed along pairLeft(a,b); the target is the actual patch-b group base-changed along pairLeft(b,a). Their bases differ by the literal scalar swap rho: B_ab ≅ B_ba, not an implicit identity.

An independently checked generic readback identifies the literal pullback.map underlying literalBaseIsoRestriction with the existing Readback.id.baseChange map. The canonical M1217 over/one/inv/mul equations are packaged without new compatibility assumptions. Readback.compId composes these with the actual nativePairBaseIso swap readback. Thus the actual native transition t satisfies:

* t ≫ p_right = p_left ≫ rho;
* one_left ≫ t = rho ≫ one_right;
* inv_left ≫ t = t ≫ inv_right;
* mul_left ≫ t = pairMap(t,t,rho) ≫ mul_right.

The square map has exactly the literal relative-square source and target and both projection equations. All five production modules are named and independently exact-type/standard-axiom checked. The chosen endpoint specializes the complete Readback to genuinely produced chosenOriginalControlledInputs, with no supplied group compatibility or model premise; it is focused/probe-only. Axiom lists are confined to propext, Classical.choice and Quot.sound.

Fixed caps/Elab.async=false, normal exports and exact declaration-name premise-suggestion exclusions are unchanged. Two parser-only record-field attempts were rejected and preserved privately; quoting the existing over field as «over» repaired syntax without changing mathematics.

STOP before any global unit/inverse/multiplication gluing or group-law assembly. M1233 Cartesian patch certificates remain available for subsequent work. Global geometric properties, full-O extension and purity are separate. Predecessor M1233; no publication implied.
