import RequestProject.Conditional.Va3Remark3215FromExtensionProperty

/-!
# Va3 Lemma 6.2.3's field `V` is a theorem

Informal source references.

* `Va3_src/Va3_2003.tex`, Remark 3.2.15 — the generic-to-integral continuation
  of an open-and-closed immersion between integral canonical models.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, field `V`
  (`Va3Remark3215CompactLevelOpenClosed`): Remark 3.2.15 applied to the
  constructed compact-level morphism `𝒞_p/𝒽₀ ⟶ 𝓜_{O_(v₂)}`.

## What is proved here

`va3Remark3215CompactLevelOpenClosed_of_icm` **derives** the field `V` of
`Va3Lemma623SourceData` from data the argument already has:

* the field `G` (Va3 3.2.14 at the compact level: the morphism is generically an
  open and a closed immersion);
* the field `N` (the normal-flat generic-clopen extension theorem);
* the two integral-canonical-model witnesses `hcompact`, `hambient` that index
  the field `V` itself;
* generic-fibre density on healthy regular test schemes, already proved in the
  repository from the source extension data `A`.

No further source input is used, so Remark 3.2.15 is no longer a caller
obligation of Va3 6.2.3 at any index.  The proof is
`ICMGeometry.Remark3215.isOpenImmersion_of_generic_clopen` and its closed
counterpart.
-/

noncomputable section

namespace VasiuICM

universe v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}

namespace Va3EffectiveGaloisComponentDescent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- **Va3 Lemma 6.2.3's field `V` (Va3 Remark 3.2.15 at the constructed compact
level), as a theorem.**

Informal source: Va3, Remark 3.2.15, as used inside the reverse direction of
Lemma 6.2.3.

The compact-level morphism `𝒞_p/𝒽₀ ⟶ 𝓜_{O_(v₂)}` is generically an open and a
closed immersion (the field `G`), both sides are integral canonical models for
the target healthy-regular test class, and Va3's normal-flat generic-clopen
extension theorem (the field `N`) extends the generic clopen decomposition of
the ambient model.  Density of the generic fibre then confines the morphism to
one clopen piece, and the extension properties of the two models identify it
with that piece.  Hence the integral morphism is itself open and closed. -/
theorem va3Remark3215CompactLevelOpenClosed_of_icm
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (G : Va3CompactLevelGenericClosedEmbedding I A K Q H R P hrestrict hEP)
    (N : ICMGeometry.NormalFlatGenericClopenExtensionTheorem
      D.targetGenericShimuraVariety.testClass)
    (hcompact : ICMGeometry.IsIntegralCanonicalModel
      D.targetGenericShimuraVariety.testClass
      (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism
      (ICMGeometry.genericFibreStruct
        (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism)
      (Iso.refl _))
    (hambient : ICMGeometry.IsIntegralCanonicalModel
      D.targetGenericShimuraVariety.testClass
      D.baseModelOverTargetPrime.structureMorphism
      (ICMGeometry.genericFibreStruct
        D.baseModelOverTargetPrime.structureMorphism)
      (Iso.refl _))
    (hp2 : p ≠ 2) :
    Va3Remark3215CompactLevelOpenClosed I A K Q H R P hrestrict hEP G
      hcompact hambient hp2 := by
  haveI := G.generic_isOpenImmersion
  haveI := G.generic_isClosedImmersion
  exact
    { integral_isOpenImmersion :=
        ICMGeometry.Remark3215.isOpenImmersion_of_generic_clopen
          (Q.componentInducedCompactQuotientToAmbient I A K H R P hrestrict hEP)
          (Q.componentInducedCompactQuotientToAmbient_over I A K H R P hrestrict hEP)
          N hambient.isHealthyRegular
          (fun fY hY => A.targetGenericFibre_dense fY hY)
          hcompact.isHealthyRegular
          hcompact.extensionProperty hambient.extensionProperty
      integral_isClosedImmersion :=
        ICMGeometry.Remark3215.isClosedImmersion_of_generic_clopen
          (Q.componentInducedCompactQuotientToAmbient I A K H R P hrestrict hEP)
          (Q.componentInducedCompactQuotientToAmbient_over I A K H R P hrestrict hEP)
          N hambient.isHealthyRegular
          (fun fY hY => A.targetGenericFibre_dense fY hY)
          hcompact.isHealthyRegular
          hcompact.extensionProperty hambient.extensionProperty }

end Va3EffectiveGaloisComponentDescent

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.Va3EffectiveGaloisComponentDescent.va3Remark3215CompactLevelOpenClosed_of_icm
