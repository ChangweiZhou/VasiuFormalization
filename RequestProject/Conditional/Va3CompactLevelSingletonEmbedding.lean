import RequestProject.Conditional.Va3CompactLevelEmbeddingObstruction

/-!
# Va3 6.2.3's field `G` from a single Hecke translate

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, field `G` (Va3 3.2.14 at the constructed
  compact level): the assembled generic map of the compact-level model into the
  ambient generic Shimura variety is an open and closed immersion.
* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement, whose generic
  comparison at a level containing the deck class is an isomorphism onto the
  adjoint object.

## What this module proves

`va3CompactLevelGenericClosedEmbedding_of_isIso` reduces the field `G` to
invertibility of the generic fibre of the **assembled** compact-level map
`∐_U 𝒞_p/𝒽₀ ⟶ 𝓜`.  In the modular production the Hecke-translate index set
`H.OrbitComponent` is a singleton (`va3H_orbitComponent_subsingleton`), so the
coproduct collapses and only the **single** translate has to be inverted.

* `isIso_sigma_ι_const_of_subsingleton` — for a constant coproduct over a
  subsingleton index every coproduct injection is an isomorphism;
* `isIso_genericFibreMap_componentInducedCompactQuotientToAmbient` — with a
  subsingleton translate index, invertibility of the generic fibre of one
  translated compact-level map gives invertibility for the assembled map;
* `va3CompactLevelGenericClosedEmbedding_of_translate_isIso` — hence Va3 6.2.3's
  field `G`, from one honest geometric statement about the chosen compact open
  subgroup.

Together with the deck obstruction of
`RequestProject/Conditional/Va3CompactLevelEmbeddingObstruction.lean` this
completes the localization of the remaining work on `G`: the input can only be
available for a compact open subgroup large enough that the projection
`𝒞_p ⟶ 𝒞_p/𝒽₀` is *not* invertible — which is exactly the corrected level
`H₀⁺ = ⟨K(3), δ⟩` of
`RequestProject/Vasiu/StandardModularCorrectedCompactQuotient.lean`.
-/

noncomputable section

namespace VasiuICM

universe v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- **For a constant coproduct over a subsingleton index set every injection is
an isomorphism.**  In Va3 6.2.3 the index set is the set of distinct ambient
Hecke translates of the selected component, and in the modular production it is
a singleton. -/
theorem isIso_sigma_ι_const_of_subsingleton {𝒞 : Type*} [Category 𝒞] {J : Type*}
    [Subsingleton J] (X : 𝒞) (U : J) [HasCoproduct fun _ : J => X] :
    IsIso (Sigma.ι (fun _ : J => X) U) := by
  refine ⟨Sigma.desc fun _ => 𝟙 X, by simp, ?_⟩
  apply Sigma.hom_ext
  intro V
  have hVU : V = U := Subsingleton.elim V U
  subst hVU
  simp

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}

namespace Va3EffectiveGaloisComponentDescent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- **A connected target generic Shimura variety has a singleton Hecke-translate
index.**  The index set of Va3 6.2.3 is the set of ranges of represented
connected components of the target generic Shimura variety; if that scheme is
connected, every such range is the whole space.  This is the general form of the
modular `va3H_orbitComponent_subsingleton`, and it does not refer to the ambient
group at all. -/
theorem subsingleton_orbitComponent_of_connected
    (H : Va3TargetComponentStabilizerData D E C)
    [ConnectedSpace D.targetGenericShimuraVariety.carrier] :
    Subsingleton H.OrbitComponent := by
  have hrange : ∀ C' : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier,
      Set.range C'.inclusion.base = Set.univ := by
    intro C'
    have h := C'.range_eq_connectedComponent
    rwa [PreconnectedSpace.connectedComponent_eq_univ] at h
  refine ⟨fun U V => Subtype.ext ?_⟩
  obtain ⟨CU, hCU⟩ := U.property
  obtain ⟨CV, hCV⟩ := V.property
  rw [← hCU, ← hCV, hrange, hrange]

/-- **One translate suffices when the Hecke-translate index is a singleton.**

Informal source: Va3, Lemma 6.2.3, field `G`.  The assembled compact-level map
is the coproduct descent of the translated maps; if the index set of distinct
ambient Hecke translates is a subsingleton, the coproduct injection at the
selected translate is invertible, so the generic fibre of the assembled map is
invertible as soon as the generic fibre of that one translated map is. -/
theorem isIso_genericFibreMap_componentInducedCompactQuotientToAmbient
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
    [Subsingleton H.OrbitComponent] (U : H.OrbitComponent)
    (hU : IsIso (ICMGeometry.genericFibreMap
      (Q.translatedCompactQuotientToAmbient I A K H R P hrestrict hEP U)
      (Q.translatedCompactQuotientToAmbient_over I A K H R P hrestrict hEP U))) :
    IsIso (ICMGeometry.genericFibreMap
      (Q.componentInducedCompactQuotientToAmbient I A K H R P hrestrict hEP)
      (Q.componentInducedCompactQuotientToAmbient_over
        I A K H R P hrestrict hEP)) := by
  haveI : IsIso (Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U) :=
    isIso_sigma_ι_const_of_subsingleton _ U
  have hiota : Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U ≫
      (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism =
      R.quotient.structMor := by
    simp [componentInducedCompactQuotientModel]
  have hcomp : Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U ≫
      Q.componentInducedCompactQuotientToAmbient I A K H R P hrestrict hEP =
      Q.translatedCompactQuotientToAmbient I A K H R P hrestrict hEP U := by
    simp [componentInducedCompactQuotientToAmbient]
  have hsplit : ICMGeometry.genericFibreMap
      (Q.translatedCompactQuotientToAmbient I A K H R P hrestrict hEP U)
      (Q.translatedCompactQuotientToAmbient_over I A K H R P hrestrict hEP U) =
      ICMGeometry.genericFibreMap
          (Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U) hiota ≫
        ICMGeometry.genericFibreMap
          (Q.componentInducedCompactQuotientToAmbient I A K H R P hrestrict hEP)
          (Q.componentInducedCompactQuotientToAmbient_over
            I A K H R P hrestrict hEP) := by
    rw [← ICMGeometry.genericFibreMap_comp]
    exact ICMGeometry.genericFibreMap_congr _ _ hcomp.symm
  haveI : IsIso (ICMGeometry.genericFibreMap
      (Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U) hiota) := by
    have hrw : ICMGeometry.genericFibreMap
        (Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U) hiota =
        (ICMGeometry.genericFibreMapIso
          (asIso (Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U))
          hiota).hom := rfl
    rw [hrw]
    infer_instance
  haveI : IsIso (ICMGeometry.genericFibreMap
        (Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U) hiota ≫
      ICMGeometry.genericFibreMap
        (Q.componentInducedCompactQuotientToAmbient I A K H R P hrestrict hEP)
        (Q.componentInducedCompactQuotientToAmbient_over
          I A K H R P hrestrict hEP)) := by
    rw [← hsplit]; exact hU
  exact IsIso.of_isIso_comp_left
    (ICMGeometry.genericFibreMap
      (Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U) hiota) _

/-- **Va3 6.2.3's field `G` from a single Hecke translate.**

Informal source: Va3, Lemma 6.2.3, field `G` (Va3 3.2.14 at the constructed
compact level).

When the Hecke-translate index set is a subsingleton, the whole field reduces to
the statement that the generic fibre of *one* translated compact-level map
`𝒞_p/𝒽₀ ⟶ 𝓜` is an isomorphism — for the modular production, that the generic
fibre of the quotient by the corrected compact open subgroup is the ambient
adjoint object. -/
def va3CompactLevelGenericClosedEmbedding_of_translate_isIso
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
    [Subsingleton H.OrbitComponent] (U : H.OrbitComponent)
    (hU : IsIso (ICMGeometry.genericFibreMap
      (Q.translatedCompactQuotientToAmbient I A K H R P hrestrict hEP U)
      (Q.translatedCompactQuotientToAmbient_over I A K H R P hrestrict hEP U))) :
    Va3CompactLevelGenericClosedEmbedding I A K Q H R P hrestrict hEP :=
  Q.va3CompactLevelGenericClosedEmbedding_of_isIso I A K H R P hrestrict hEP
    (Q.isIso_genericFibreMap_componentInducedCompactQuotientToAmbient
      I A K H R P hrestrict hEP U hU)

end Va3EffectiveGaloisComponentDescent

end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.isIso_sigma_ι_const_of_subsingleton
#print axioms
  VasiuICM.Va3EffectiveGaloisComponentDescent.isIso_genericFibreMap_componentInducedCompactQuotientToAmbient
#print axioms
  VasiuICM.Va3EffectiveGaloisComponentDescent.va3CompactLevelGenericClosedEmbedding_of_translate_isIso
