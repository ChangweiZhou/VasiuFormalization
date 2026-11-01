# Original M1 regularity / healthiness interface — source diagnosis

Date: 2026-10-31. Read-only source diagnosis, not a theorem or predicate repair. No compilation, remote mutation, dependency change, or new donor was used.

## 1. Immutable evidence

Repository: `ChangweiZhou/VasiuFormalization`. Lean code references below are exact blobs in the preserved M1156 tree at commit `2b51888f6e779eda387fedead8a0914b063ce5ed`. The paper was located at `Va3_src/Va3_2003.tex`, then fetched again by immutable blob `caea0e1cde70a2cd7615aa00740bce342995d380` (SHA256 `ef2729ea953ee4fd6c1b5b9018503d7a39ba4a929561e9b930d77de29680f313`).

Exact local copies are in `recovery-20261031/source-interface-evidence/`. `SOURCE_RECEIPT.json` records all expected Git blob hashes, reconstructed Git blob hashes and SHA256 hashes; all eight match. These are evidence copies, not installed production modules.

## 2. What the actual original target requires

* `RequestProject/Vasiu/M1FiniteTransfer.lean`, blob `f28db58994079254b1796bfa7fdcb68a80e21842`, lines 7–8: `M1Production.modularFiniteTransferData` is an abbreviation of `ModularCurveLiteralSemantics.correctedPreabelianFiniteTransferData`.
* `RequestProject/Vasiu/StandardModularFiniteTransferData.lean`, blob `c25555fd512bc891bdb3777ca4eb61b631348053`, lines 67–75: constructor accepts the actual all-level cover, a `coverHealthy` proof for its structure morphism, and integrality of its projection. Lines 149–151 relay those objects/proofs into the result.
* `RequestProject/Conditional/CorrectedPreabelianTransferDataCore.lean`, blob `de2e7690f186f5581a4e3460bb09d72c9f06dea3`, lines 294–308: the resulting structure contains `coverAllLevel : AllLevelCoverWithEP ... coverModel.structureMorphism` and **`coverAllLevel_healthy : ...testClass.IsHealthyRegular coverAllLevel.structureMorphism`**. This is the FULL object, not its finite quotient. Lines 309–310 separately require its projection to the finite model to be integral.
* `RequestProject/Vasiu/StandardModularActualFiniteProduction.lean`, blob `f4a44871b820c3702ee6e28daa07670ed7302c8e`, lines 63–84: `ActualModularProductionInput` includes this same full-object healthy field (lines 79–83). `transferData`, lines 106–116, passes it to the original constructor.

Consequently, although the constructor merely relays this field rather than deriving another geometric fact from it, deleting it would change the exact original result type. The checked independent source conclusions do not by themselves inhabit this original target. No deletion, replacement class, or core-to-original coercion is proposed here.

## 3. Actual healthiness semantics vs the smooth subcase

`RequestProject/Conditional/IntegralCanonicalModelGeometry.lean`, blob `7ca3b53617ac97a629e48f0f838341f78616ffe0`:

* Lines 233–252 explicitly explain that genuine healthiness is extension of abelian schemes across extensible pairs; it is isolated as a source boundary rather than proved by the module.
* Lines 253–260 define `HealthyRegularTestClass` with an arbitrary predicate on the **actual** structure morphism and only the implication `healthy_of_smooth`.
* Lines 268–270 define `smoothTestClass.IsHealthyRegular f := Smooth f`. This is documented as a genuine **subcase**, not the full Vasiu class.

Pinned Mathlib `AlgebraicGeometry/Morphisms/Smooth.lean`, lines 238–240, gives `Smooth f → LocallyOfFinitePresentation f`. Thus choosing the smooth test class for the full healthy field imposes local finite presentation of the infinite-level object. Nothing in the new stalk-Noetherian theorem supplies that, and it is not the source's full-object smoothness condition.

The existing `RequestProject/Conditional/FullPrimeToPCanonicalModel.lean`, blob `77726fea0330f3da4330520b0bb9f330b95baad3`, lines 8–43 and 94–125, already distinguishes the full pro-étale object from its finite-type smooth quotients, and deliberately excludes full-object Mathlib Smooth/LFP. This is a separately stated faithful source conclusion, not a way to erase the original healthy field.

## 4. Exact paper evidence and the neighborhood obligation

Original path `Va3_src/Va3_2003.tex`, immutable blob above:

* **Line 1369, §3.2.1.1(4)** explicitly includes the phrase: “any locally noetherian healthy normal scheme (and so any healthy regular scheme)”. This is direct evidence that the source's healthy-regular language carries local-Noetherian geometry; a merely pointwise substitute must not be silently introduced.
* **Lines 1315–1322, §3.2.1(1)–(2)** define extensible pairs and healthiness using extension of abelian schemes. This is stronger and different from the target's own morphism-extension property.
* **Line 1437, §3.2.2(1)** gives the regular-formally-smooth healthiness implication under `e < p−1`.
* **Lines 1471–1475, §3.2.2(4)(C)** give pro-étale stability for **healthy normal** schemes. The displayed statement is not a proof that arbitrary pro-étale limits have locally Noetherian affine neighborhoods. Regularity/local-Noetherianness cannot be smuggled into that consequence.
* **Line 4712, proof of §6.2.3** calls the full component “regular formally smooth” and separately calls its quotient “smooth quasi-compact”, with a pro-étale map between them. These are distinct requirements on distinct objects; full-object LFP is not asserted there.

M1174 proves Noetherianness of the actual local ring H and of every literal full-scheme stalk. This is substantive, but **not** a proof that the full scheme is locally Noetherian. Noetherianness of every prime localization of an arbitrary ring does not in general imply Noetherianness of the ring, or an open neighborhood theorem.

Pinned Mathlib's actual scheme predicate makes the stronger requirement explicit: `AlgebraicGeometry/Noetherian.lean`, lines 56–60, defines `IsLocallyNoetherian X` by Noetherianness of `Γ(X,U)` for every affine open U. For the actual affine full model, this in particular requires Noetherianness of its global coordinate ring. A proof must establish this actual neighborhood/global-ring obligation, or explicitly resolve the source's convention with additional justified evidence. It cannot be replaced by the M1174 stalk statement.

**Unresolved source-stage/limit obligation:** produce genuine noetherian affine neighborhoods for the literal full inverse-limit scheme (equivalently, an appropriate actual-ring theorem yielding the Mathlib scheme predicate), while retaining the original infinite-level scheme. Neither finite-stage Noetherianness nor pointwise local-ring descent is such a producer. No existence or impossibility claim for these neighborhoods is made in this memo. The generic possibility of a non-Noetherian pro-étale limit is a reason to check this before promising a theorem.

## 5. Independent coefficient regularity route, without claiming completion

The restored original coefficient ring is literally `O[B,C]/(B³−(B+C)³)` localized at `C*a3*smoothFactor` (`StandardModularIntegralLevelThreeAlgebra.lean`, definitions around lines 56–94). The checked original Jacobian module proves the B-derivative `−3*C*(2*B+C)` is a unit when 3 is a unit: its square is `−3*C⁴`, and C is already a unit. The checked `OriginalLevelThreeCoefficientSmooth.originalCoordinateRing_smooth` constructs a genuine submersive presentation of that SAME ring.

A mathematically valid next coefficient step is an actual local étale presentation over `O[C]` using this Jacobian, or an explicit same-ring localization presentation obtained by the unit coordinate `t=B/C`, with relation `t²+t+1=0`. Over the original unramified p≥5 base, the latter is an étale quadratic coefficient extension before localization. Such a presentation can support the true coefficient regular-local numerical criterion; it is not yet established by this memo. Pinned local-structure APIs include `Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial`; the focused pinned inspection did not find a ready general smooth-implies-regular-local/scheme theorem. Source_iso owns the dimension/generator transfer work; this memo does not duplicate it or declare its coefficient premise proved.

Even after coefficient regularity and its actual stalk transfer are proved, the full local-Noetherian neighborhood obligation, genuine formal-smoothness interpretation, and genuine healthy-regular source-class/abelian-extension bridge remain separately identifiable. Regular stalks alone are not an automatic proof of the original `coverAllLevel_healthy` field; arbitrary `T.IsHealthyRegular` cannot be derived from them using the existing single `healthy_of_smooth` axiom.

## 6. Exact status

No theorem conclusion was weakened and no healthiness predicate was changed. This memo records (i) source and target evidence, (ii) what M1174 closes, and (iii) the genuine remaining obligations. It does not certify original M1 or full Target M as complete.
