import RequestProject.Vasiu.StandardModularVa3ReflexGaloisBase

/-!
# Two more fields of Va3 Lemma 6.2.3 at the modular indices

Va3, Lemma 6.2.3 (`Va3_src/Va3_2003.tex`) is applied in this development
through `Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData`, whose
seventeen fields are the source's own hypotheses at their exact dependent
indices.  Besides the reflex-generated Galois base `E`
(`StandardModularVa3ReflexGaloisBase`), two further fields are *theorems* for
the modular data rather than inputs, and this module proves them:

* `hp2` — Va3's standing assumption `p ≠ 2`, an immediate consequence of the
  production hypothesis `5 ≤ p` (`VasiuICM.StandardModularVa3SourceFields.hp2`);
* `hrestrict` — the source's restriction clause "a healthy regular scheme over
  `O_(v₂)` is healthy regular over `O_(v)` after composing with the arithmetic
  base morphism".  In the modular specialization all reflex fields are the one
  computed field `ℚ` and the target prime *is* the base prime, so the
  arithmetic base morphism is the spectrum of the canonical identification of
  the two (equal) local rings; the clause is then a transport along that
  equality and needs no test-class hypothesis at all
  (`VasiuICM.StandardModularVa3SourceFields.hrestrict`).

The general transport lemma `healthyRegular_localRingEquivOfEq` is stated for
an arbitrary family of healthy-regular test classes indexed by the primes of
one reflex field, so it makes no assumption about the boundary's class beyond
what `HealthyRegularTestClass` already carries.

Nothing here asserts a component comparison, a descent datum, a model, or a
transfer conclusion.
-/

noncomputable section
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry

namespace VasiuICM
namespace StandardModularVa3SourceFields

open ModularCurveLiteralSemantics

/-- **Transport of healthy regularity along equal reflex primes.**

If two reflex-prime records of the same reflex field are equal, then the
spectrum of the canonical identification of their local rings is the identity
after that equality is substituted, so a healthy regular test scheme over the
one is healthy regular over the other after composition.  This is the only
geometric content needed for Va3 6.2.3's restriction clause when the source
and target reflex primes coincide. -/
theorem healthyRegular_localRingEquivOfEq
    {F : ReflexNumberField} {v w : ReflexPrimeDatum F} (e : v = w)
    (T : (u : ReflexPrimeDatum F) → ICMGeometry.HealthyRegularTestClass u.localRing)
    {Y : Scheme.{0}} (fY : Y ⟶ ICMGeometry.baseScheme w.localRing)
    (h : (T w).IsHealthyRegular fY) :
    (T v).IsHealthyRegular
      (fY ≫ Spec.map (CommRingCat.ofHom
        (ReflexPrimeDatum.localRingEquivOfEq e).toRingHom)) := by
  subst e
  simpa [ReflexPrimeDatum.localRingEquivOfEq] using! h

variable {p : ℕ} {hp : p.Prime} {Lb : GoodEmbeddingBoundary}
variable {B : ModelGeometryBoundary boundary}

/-- **The `hrestrict` field of `Va3Lemma623SourceData` at the modular
indices.**

Va3 6.2.3 restricts a healthy regular test scheme from the target reflex base
to the base reflex base.  For the modular data the two reflex fields are the
same computed field `ℚ` and the target prime is the base prime
(`StandardModularVa3Arithmetic.targetPrime_eq`), and the arithmetic base map is
the spectrum of the canonical identification of the two local rings
(`StandardModularVa3Arithmetic.localizationHom_eq`).  Restriction is therefore
the transport above.  No property of the boundary's healthy-regular class is
used beyond its being one fixed class per arithmetic base. -/
theorem hrestrict_apply (D : CorrectedPreabelianTransferData p hp boundary Lb B)
    {Y : Scheme.{0}} (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing)
    (h : D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY) :
    D.baseGenericShimuraVariety.testClass.IsHealthyRegular
      (fY ≫ D.arithmeticBaseMap.baseMap) := by
  have hbase : D.baseGenericShimuraVariety.testClass =
      B.healthyRegularTestClass (boundary.reflexField (.adjoint)) D.basePrime :=
    B.genericShimuraVariety_testClass _ _ _ _ _
  have htarget : D.targetGenericShimuraVariety.testClass =
      B.healthyRegularTestClass (boundary.reflexField (.adjoint)) D.targetPrime :=
    B.genericShimuraVariety_testClass _ _ _ _ _
  rw [htarget] at h
  rw [hbase]
  have hmap : D.arithmeticBaseMap.baseMap =
      Spec.map (CommRingCat.ofHom
        (ReflexPrimeDatum.localRingEquivOfEq
          (StandardModularVa3Arithmetic.targetPrime_eq D).symm).toRingHom) := by
    change Spec.map (CommRingCat.ofHom D.localizationHom) = _
    rw [StandardModularVa3Arithmetic.localizationHom_eq D]
  rw [hmap]
  exact healthyRegular_localRingEquivOfEq
    (StandardModularVa3Arithmetic.targetPrime_eq D).symm
    (fun u => B.healthyRegularTestClass (boundary.reflexField (.adjoint)) u) fY h

/-- The same statement in exactly the shape of the `hrestrict` field of
`Va3Lemma623SourceData`. -/
theorem hrestrict (D : CorrectedPreabelianTransferData p hp boundary Lb B) :
    ∀ {Y : Scheme.{0}} (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap) :=
  fun fY h => hrestrict_apply D fY h

/-- **The `hp2` field of `Va3Lemma623SourceData`.**

Va3 6.2.3 assumes `p ≠ 2`; the production hypothesis is the stronger
`5 ≤ p`. -/
theorem hp2 (five_le_p : 5 ≤ p) : p ≠ 2 := by omega

/-! ## The focused modular producer of Va3's source package -/

open Va3EffectiveGaloisComponentDescent

/-- **The focused modular producer of Va3 Lemma 6.2.3's source package.**

Three of the seventeen fields are supplied internally rather than by the
caller: the reflex-generated finite Galois base `E`
(`StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase`), the restriction
clause `hrestrict`, and Va3's standing hypothesis `hp2 : p ≠ 2`, which is
derived from `5 ≤ p`.  Since iteration 4 the old finite-level extension property of the base
model, `hEP : D.BaseFiniteLevelEP`, is an explicit input (it is no longer a field of the
transfer data).  The remaining fourteen fields are still explicit; each
one removed from this signature is one field of Va3 6.2.3 proved at the
modular indices. -/
def modularVa3Lemma623SourceData
    (D : CorrectedPreabelianTransferData p hp boundary Lb B) (five_le_p : 5 ≤ p)
    [IsDomain D.targetPrime.localRing]
    [IsSeparated D.baseModelOverTargetPrime.structureMorphism]
    (hEP : D.BaseFiniteLevelEP)
    (C : Va3GenericComponentComparison D
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D))
    (I : Va3SourceIntegralComponent D
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D) C)
    (A : (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D).SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D) C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D) C H)
    (N : ICMGeometry.NormalFlatGenericClopenExtensionTheorem
      D.targetGenericShimuraVariety.testClass)
    (SFF : Va3SelectedSourceComponentFaithfulFlatness I)
    (T : Va3CompactQuotientExtensionPropertyDescent I A K Q H R)
    (G : Va3CompactLevelGenericClosedEmbedding I A K Q H R P
      (Va3AmbientIntegralData.ofFiniteLevelEP (hrestrict D) hEP))
    (V : Va3Remark3215CompactLevelOpenClosed I A K Q H R P
      (Va3AmbientIntegralData.ofFiniteLevelEP (hrestrict D) hEP) G
      (Q.componentInducedCompactQuotientModel_isICM I A K H R N SFF T) (hp2 five_le_p))
    (F : Va3CompactQuotientProFinite I A K Q H R)
    (hsmooth : Smooth
      ((StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D).sourceComponentStructure
        I.sourceComponent)) :
    Va3Lemma623SourceData D where
  E := StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase D
  C := C
  I := I
  A := A
  K := K
  Q := Q
  H := H
  R := R
  P := P
  J := Va3AmbientIntegralData.ofFiniteLevelEP (hrestrict D) hEP
  N := N
  SFF := SFF
  T := T
  G := G
  hp2 := hp2 five_le_p
  V := V
  F := F
  legacyComponentSmooth := hsmooth

end StandardModularVa3SourceFields
end VasiuICM
