import RequestProject.Vasiu.SmoothSourceExtensionData
import RequestProject.Vasiu.StandardModularFixedModelBoundary
import RequestProject.Vasiu.StandardModularVa3SourceFields

/-!
# The `A` field of Va3 Lemma 6.2.3 at the fixed modular boundary

Informal source reference: `Va3_src/Va3_2003.tex`, Lemma 6.2.3 — the
healthy-base-change package used to extend the auxiliary source model to the
finite Galois reflex base before descending.  In this development it is the
field `A : E.SourceExtensionData` of
`Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData`.

`RequestProject/Vasiu/SmoothSourceExtensionData.lean` proves all seven of its
clauses at the *trivial* Galois base whenever the ambient boundary interprets
healthy regularity by the smooth test class and the arithmetic base map is
smooth.  Both hypotheses are theorems at the fixed modular boundary of
`RequestProject/Vasiu/StandardModularFixedModelBoundary.lean`:

* its healthy-regular test class is by construction the smooth class of each
  arithmetic base, so the two test-class clauses hold at every transfer datum
  over it (`coverGenericShimuraVariety_testClass`,
  `targetGenericShimuraVariety_testClass`);
* the modular arithmetic base map is an isomorphism
  (`StandardModularVa3Arithmetic.arithmeticBaseMap_isIso`), hence smooth.

Therefore `modularVa3SourceExtensionData` constructs the field `A` at the
reflex-generated Galois base `StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase`
used by the modular producer of Va3's source package, for **every** transfer
datum over the fixed modular boundary; it is no longer a caller input there.

Nothing here asserts a component comparison, a descent datum, a model, or a
transfer conclusion.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry

namespace VasiuICM
namespace StandardModularVa3SourceExtensionData

open ModularCurveLiteralSemantics

variable {p : ℕ} {hp : p.Prime} {Lb : GoodEmbeddingBoundary}

/-- At the fixed modular boundary the cover's generic Shimura variety carries
the smooth test class, because that boundary's healthy-regular class is the
smooth class of the arithmetic base. -/
theorem coverGenericShimuraVariety_testClass
    (D : CorrectedPreabelianTransferData p hp boundary Lb
      (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp)) :
    D.coverGenericShimuraVariety.testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass D.basePrime.localRing :=
  (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp).genericShimuraVariety_testClass
    _ _ _ _ _

/-- At the fixed modular boundary the target's generic Shimura variety carries
the smooth test class. -/
theorem targetGenericShimuraVariety_testClass
    (D : CorrectedPreabelianTransferData p hp boundary Lb
      (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp)) :
    D.targetGenericShimuraVariety.testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass D.targetPrime.localRing :=
  (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp).genericShimuraVariety_testClass
    _ _ _ _ _

/-- The modular arithmetic base map is smooth: it is an isomorphism, because
the target reflex prime is the base reflex prime. -/
theorem arithmeticBaseMap_smooth
    (D : CorrectedPreabelianTransferData p hp boundary Lb
      (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp)) :
    Smooth D.arithmeticBaseMap.baseMap := by
  haveI := StandardModularVa3Arithmetic.arithmeticBaseMap_isIso D
  infer_instance

/-- **The `A` field of Va3 Lemma 6.2.3 at the fixed modular boundary.**

All seven clauses of `Va3FiniteGaloisBase.SourceExtensionData` at the
reflex-generated Galois base — which for the modular data is the trivial
Galois base — are supplied by `trivialGaloisBase_sourceExtensionData`, whose
three hypotheses are the two test-class identities and the smoothness of the
arithmetic base map proved above. -/
def modularVa3SourceExtensionData
    (D : CorrectedPreabelianTransferData p hp boundary Lb
      (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp)) :
    (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D).SourceExtensionData :=
  trivialGaloisBase_sourceExtensionData D
    (coverGenericShimuraVariety_testClass D)
    (targetGenericShimuraVariety_testClass D)
    (arithmeticBaseMap_smooth D)


open Va3EffectiveGaloisComponentDescent in
/-- **The focused producer of Va3 Lemma 6.2.3's source package at the fixed
modular boundary.**

Compared with `StandardModularVa3SourceFields.modularVa3Lemma623SourceData`,
the healthy-base-change package `A` is no longer an argument: it is the
constructed `modularVa3SourceExtensionData`.  Four of the seventeen fields —
`E`, `A`, `hrestrict` and `hp2` — are therefore supplied internally at the
fixed modular boundary. -/
def fixedModularVa3Lemma623SourceData
    (D : CorrectedPreabelianTransferData p hp boundary Lb
      (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp))
    (five_le_p : 5 ≤ p)
    [IsDomain D.targetPrime.localRing]
    [IsSeparated D.baseModelOverTargetPrime.structureMorphism]
    (hEP : D.BaseFiniteLevelEP)
    (C : Va3GenericComponentComparison D
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D))
    (I : Va3SourceIntegralComponent D
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D) C)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum (modularVa3SourceExtensionData D) K))
    (H : Va3TargetComponentStabilizerData D
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D) C)
    (R : Va3TargetComponentCompactQuotientData I (modularVa3SourceExtensionData D) K Q H)
    (P : Va3FiniteAdelicMapCompatibility D
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D) C H)
    (N : ICMGeometry.NormalFlatGenericClopenExtensionTheorem
      D.targetGenericShimuraVariety.testClass)
    (SFF : Va3SelectedSourceComponentFaithfulFlatness I)
    (T : Va3CompactQuotientExtensionPropertyDescent I (modularVa3SourceExtensionData D) K Q H R)
    (G : Va3CompactLevelGenericClosedEmbedding I (modularVa3SourceExtensionData D) K Q H R P
      (Va3AmbientIntegralData.ofFiniteLevelEP (StandardModularVa3SourceFields.hrestrict D) hEP))
    (V : Va3Remark3215CompactLevelOpenClosed I (modularVa3SourceExtensionData D) K Q H R P
      (Va3AmbientIntegralData.ofFiniteLevelEP (StandardModularVa3SourceFields.hrestrict D) hEP) G
      (Q.componentInducedCompactQuotientModel_isICM I (modularVa3SourceExtensionData D) K H R N SFF T)
      (StandardModularVa3SourceFields.hp2 five_le_p))
    (F : Va3CompactQuotientProFinite I (modularVa3SourceExtensionData D) K Q H R)
    (hsmooth : Smooth
      ((StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D).sourceComponentStructure
        I.sourceComponent)) :
    Va3Lemma623SourceData D :=
  StandardModularVa3SourceFields.modularVa3Lemma623SourceData D five_le_p hEP C I
    (modularVa3SourceExtensionData D) K Q H R P N SFF T G V F hsmooth

end StandardModularVa3SourceExtensionData
end VasiuICM
