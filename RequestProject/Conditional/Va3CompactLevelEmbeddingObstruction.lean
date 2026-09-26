import RequestProject.Conditional.Va3ComponentNormalization

/-!
# The deck obstruction to Va3 3.2.14 at a collapsed compact quotient

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, field `G` (Va3 3.2.14 at the constructed
  compact level): after quotienting the Mumford-descended component `𝒞_p` by
  the compact open subgroup `𝒽₀`, the assembled generic map into the ambient
  generic Shimura variety is an open and closed immersion.
* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement, whose comparison
  morphism is the quotient of the Hodge cover by the deck group of that
  covering.
* `Va3_src/Va3_2003.tex`, §3.2.3(1) and §2.4: the prime-to-`p` Hecke action and
  the equivariance of the generic Shimura morphism, i.e. the field `P`.

## What this module proves

Va3 6.2.3's field `G` asserts in particular that the assembled compact-level
generic map is an **open immersion**, hence a monomorphism.  The assembled map
factors as

`∐_U 𝒞_p  --proj-->  ∐_U 𝒞_p/𝒽₀  ---->  𝓜`,

the generic fibre of the source of `proj` is the whole target generic Shimura
variety (`componentInducedTargetGenericIso`), and its composite to `𝓜` is the
actual generic comparison
`D.targetGenericToBaseChange D.targetGenericFunctoriality`.

Consequently, **whenever the compact-quotient projection is invertible** — i.e.
whenever `𝒽₀` acts trivially on `𝒞_p`, so that the quotient removes nothing —
the field `G` forces every automorphism of the target generic Shimura variety
over the reflex field commuting with that comparison to be the identity
(`va3CompactLevelGenericClosedEmbedding_deckAut_eq_id`).

The packaged consequence
`isEmpty_va3CompactLevelGenericClosedEmbedding_of_ambient_deck` is the precise
mismatch: if some ambient Hecke element acts **nontrivially** on the target
generic Shimura variety but **trivially** on the ambient generic model through
the finite-adelic homomorphism of the field `P` — which is exactly the
situation of a degree-two adjoint quotient, whose deck class lies in the level
of the ambient adjoint model — then no field `G` exists for a compact quotient
whose projection is invertible.

So the compact open subgroup must be large enough to remove the deck class; a
subgroup acting trivially on `𝒞_p` is not.  Nothing here weakens `G`: the
field type is untouched, and what is proved is that it cannot be satisfied in
that branch.
-/

noncomputable section

namespace VasiuICM

universe v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}

namespace Va3FiniteAdelicMapCompatibility

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}
  {H : Va3TargetComponentStabilizerData D E C}

/-- **An ambient Hecke element whose image acts trivially on the ambient model
coequalizes the generic comparison.**

Informal source: Va3 §2.4 (equivariance of the generic Shimura morphism, the
field `P`) together with §3.2.3(1).  This is the general form of the field
`P`'s compact-kernel invariance: the compact open subgroup is used there only
through the triviality of the induced action, and the same computation applies
to any element with that property. -/
theorem ambientAction_targetGenericToBaseChange_invariant
    (P : Va3FiniteAdelicMapCompatibility D E C H) (gamma : H.ambientGroup)
    (hgamma : P.baseGenericAction (P.finiteAdelicMap gamma) = 1) :
    (H.ambientGenericAction gamma).toHom ≫
        (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom =
      (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom := by
  have h0 : (H.ambientGenericAction gamma).toHom ≫
      D.targetGenericToBaseChangeLift = D.targetGenericToBaseChangeLift := by
    rw [P.targetGeneric_equivariant, hgamma]
    simp
  have h := congrArg (fun z => z ≫
      ICMGeometry.genericFibreProj
        D.baseModelOverTargetPrime.structureMorphism) h0
  simpa only [Category.assoc,
    CorrectedPreabelianTransferData.targetGenericToBaseChangeLift_proj] using h

end Va3FiniteAdelicMapCompatibility

namespace Va3EffectiveGaloisComponentDescent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- The assembled component-induced morphism to the ambient integral model is a
morphism over the target reflex localization: it is the composite of the
compact-quotient projection with the compact-level morphism, both of which lie
over that base. -/
theorem componentInducedToAmbient_over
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
    (hEP : D.BaseFiniteLevelEP) :
    Q.componentInducedToAmbient I A K H P hrestrict hEP ≫
        D.baseModelOverTargetPrime.structureMorphism =
      (Q.componentInducedTargetModel I A K H).structureMorphism := by
  rw [← Q.componentInducedCompactQuotient_factorization I A K H R P hrestrict hEP,
    Category.assoc,
    Q.componentInducedCompactQuotientToAmbient_over I A K H R P hrestrict hEP,
    Q.componentInducedCompactQuotientProjection_over I A K H R]

/-- **The deck obstruction to Va3 6.2.3's field `G` at a collapsed compact
quotient.**

Informal source: Va3, Lemma 6.2.3, field `G` (Va3 3.2.14 at the constructed
compact level), together with §3.2.7(2).

Assume the compact-quotient projection `𝒞_p ⟶ 𝒞_p/𝒽₀` is invertible, i.e. the
chosen compact open subgroup removes nothing from the Mumford-descended
component.  Then Va3 3.2.14 at that level forces every automorphism `σ` of the
target generic Shimura variety over the target reflex field which commutes
with the actual generic comparison into the ambient model to be the identity.

The proof is the source's own factorization: the compact-level generic map is
an open immersion, hence a monomorphism; the compact-quotient projection is
invertible; and the generic fibre of the component-induced target model *is*
the target generic Shimura variety, with the comparison as its composite to
the ambient model. -/
theorem va3CompactLevelGenericClosedEmbedding_deckAut_eq_id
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
    [IsIso R.quotient.proj]
    (sigma : D.targetGenericShimuraVariety.carrier ⟶
      D.targetGenericShimuraVariety.carrier)
    (hstruct : sigma ≫ D.targetGenericShimuraVariety.structureMorphism =
      D.targetGenericShimuraVariety.structureMorphism)
    (hcomm : sigma ≫
        (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom =
      (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom) :
    sigma = 𝟙 _ := by
  have hfact :=
    Q.componentInducedCompactQuotient_factorization I A K H R P hrestrict hEP
  have hcq2a := Q.componentInducedCompactQuotientToAmbient_over
    I A K H R P hrestrict hEP
  have hproj := Q.componentInducedCompactQuotientProjection_over I A K H R
  have hu := Q.componentInducedToAmbient_over I A K H R P hrestrict hEP
  have hsplit :
      ICMGeometry.genericFibreMap
          (Q.componentInducedToAmbient I A K H P hrestrict hEP) hu =
        ICMGeometry.genericFibreMap
            (Q.componentInducedCompactQuotientProjection I A K H R) hproj ≫
          ICMGeometry.genericFibreMap
            (Q.componentInducedCompactQuotientToAmbient I A K H R P hrestrict hEP)
            hcq2a := by
    rw [← ICMGeometry.genericFibreMap_comp]
    exact ICMGeometry.genericFibreMap_congr _ _ hfact.symm
  haveI : IsIso (ICMGeometry.genericFibreMap
      (Q.componentInducedCompactQuotientProjection I A K H R) hproj) := by
    have hiso : ICMGeometry.genericFibreMap
        (Q.componentInducedCompactQuotientProjection I A K H R) hproj =
        (ICMGeometry.genericFibreMapIso
          (asIso (Q.componentInducedCompactQuotientProjection I A K H R))
          hproj).hom := rfl
    rw [hiso]
    infer_instance
  haveI := G.generic_isOpenImmersion
  haveI : Mono (ICMGeometry.genericFibreMap
      (Q.componentInducedToAmbient I A K H P hrestrict hEP) hu) := by
    rw [hsplit]; infer_instance
  have hcmp_struct :
      (Q.componentInducedTargetGenericIso I A K H).hom ≫
        D.targetGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct
        (Q.componentInducedTargetModel I A K H).structureMorphism :=
    Q.componentInducedTargetGenericIso_over I A K H
  have hcmp_inv_struct : (Q.componentInducedTargetGenericIso I A K H).inv ≫
      ICMGeometry.genericFibreStruct
        (Q.componentInducedTargetModel I A K H).structureMorphism =
      D.targetGenericShimuraVariety.structureMorphism := by
    rw [← hcmp_struct, Iso.inv_hom_id_assoc]
  have hcmp_amb := Q.componentInducedTargetGenericIso_toAmbient
    I A K H P hrestrict hEP
  have hpsi : ((Q.componentInducedTargetGenericIso I A K H).hom ≫ sigma ≫
        (Q.componentInducedTargetGenericIso I A K H).inv) ≫
      ICMGeometry.genericFibreMap
        (Q.componentInducedToAmbient I A K H P hrestrict hEP) hu =
      ICMGeometry.genericFibreMap
        (Q.componentInducedToAmbient I A K H P hrestrict hEP) hu := by
    apply ICMGeometry.genericFibre_hom_ext
    · rw [Category.assoc, ICMGeometry.genericFibreMap_proj, ← hcmp_amb]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [hcomm]
    · rw [Category.assoc, ICMGeometry.genericFibreMap_struct]
      simp only [Category.assoc, hcmp_inv_struct, hstruct]
      exact hcmp_struct
  have hid : (Q.componentInducedTargetGenericIso I A K H).hom ≫ sigma ≫
      (Q.componentInducedTargetGenericIso I A K H).inv = 𝟙 _ := by
    rw [← Category.id_comp (ICMGeometry.genericFibreMap
      (Q.componentInducedToAmbient I A K H P hrestrict hEP) hu)] at hpsi
    exact (cancel_mono _).mp hpsi
  have hconj := congrArg (fun z => (Q.componentInducedTargetGenericIso I A K H).inv ≫
    z ≫ (Q.componentInducedTargetGenericIso I A K H).hom) hid
  simpa using hconj

/-- **The precise mismatch: a compact quotient that removes nothing cannot
satisfy Va3 3.2.14 in the presence of a deck class.**

Informal source: Va3, Lemma 6.2.3, fields `G` and `P`, together with §3.2.7(2).

Suppose some element of the ambient prime-to-`p` group acts nontrivially on
the target generic Shimura variety but trivially, through the finite-adelic
homomorphism of the field `P`, on the generic fibre of the ambient integral
model — this is exactly the deck class of a degree-two adjoint quotient, which
lies in the level of the ambient adjoint model.  Then no field `G` exists for
a compact quotient whose projection is invertible.

Equivalently: to satisfy Va3 3.2.14 the compact open subgroup `𝒽₀` must be
chosen large enough to contain that deck class, in which case the projection
`𝒞_p ⟶ 𝒞_p/𝒽₀` is *not* invertible. -/
theorem isEmpty_va3CompactLevelGenericClosedEmbedding_of_ambient_deck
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
    [IsIso R.quotient.proj]
    (gamma : H.ambientGroup)
    (hact : H.ambientGenericAction gamma ≠ 1)
    (hbase : P.baseGenericAction (P.finiteAdelicMap gamma) = 1) :
    IsEmpty (Va3CompactLevelGenericClosedEmbedding I A K Q H R P hrestrict hEP) := by
  refine ⟨fun G => hact ?_⟩
  apply FiniteLevel.AutOver.toHom_injective
  rw [FiniteLevel.AutOver.toHom_one]
  exact va3CompactLevelGenericClosedEmbedding_deckAut_eq_id I A K Q H R P
    hrestrict hEP G _
    (FiniteLevel.AutOver.toHom_over (H.ambientGenericAction gamma))
    (P.ambientAction_targetGenericToBaseChange_invariant gamma hbase)

/-- **The intended route to Va3 6.2.3's field `G`.**

Informal source: Va3, Lemma 6.2.3, field `G` (Va3 3.2.14 at the constructed
compact level), proved in the source by identifying the compact-level object
with an open-and-closed part of the ambient generic Shimura variety.

If the generic fibre of the assembled compact-level morphism is an
*isomorphism* onto its target, both clauses of the field follow.  Together
with `isEmpty_va3CompactLevelGenericClosedEmbedding_of_ambient_deck` this
locates the remaining work exactly: such an isomorphism can only exist for a
compact open subgroup large enough that the projection `𝒞_p ⟶ 𝒞_p/𝒽₀` is not
invertible. -/
def va3CompactLevelGenericClosedEmbedding_of_isIso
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
    (hiso : IsIso (ICMGeometry.genericFibreMap
      (Q.componentInducedCompactQuotientToAmbient I A K H R P hrestrict hEP)
      (Q.componentInducedCompactQuotientToAmbient_over
        I A K H R P hrestrict hEP))) :
    Va3CompactLevelGenericClosedEmbedding I A K Q H R P hrestrict hEP where
  generic_isOpenImmersion := by
    haveI := hiso
    infer_instance
  generic_isClosedImmersion := by
    haveI := hiso
    infer_instance

/-! ## The converse direction: a genuine quotient gives a nontrivial transfer -/

/-- The fold map of the Hecke-translate coproduct of copies of the
Mumford-descended component. -/
noncomputable def descendedComponentFold
    {I : Va3SourceIntegralComponent D E C} {A : E.SourceExtensionData}
    {K : I.BaseChangeCompatibility}
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    (∐ fun _ : H.OrbitComponent => Q.descendedComponent.carrier) ⟶
      Q.descendedComponent.carrier :=
  Limits.Sigma.desc fun _ : H.OrbitComponent => 𝟙 _

/-- The two fold maps intertwine the componentwise and the single
compact-quotient projection. -/
theorem descendedComponentFold_proj
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    Q.descendedComponentFold H ≫ R.quotient.proj =
      Q.componentInducedCompactQuotientProjection I A K H R ≫
        compactQuotientFold H R := by
  apply Limits.Sigma.hom_ext
  intro U
  rw [← Category.assoc, ← Category.assoc,
    Q.sigma_ι_componentInducedCompactQuotientProjection I A K H R U]
  simp [descendedComponentFold, compactQuotientFold]

/-- **A collapsed component-induced projection forces a collapsed compact
quotient.**

The converse of `componentInducedCompactQuotientProjection_isIso`: the
assembled projection is invertible only if the single compact-quotient
projection `𝒞_p ⟶ 𝒞_p/𝒽₀` already is.  The selected component provides the
Hecke-translate index at which the coproduct is split. -/
theorem isIso_proj_of_componentInducedCompactQuotientProjection_isIso
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    [IsIso (Q.componentInducedCompactQuotientProjection I A K H R)] :
    IsIso R.quotient.proj := by
  classical
  let U : H.OrbitComponent :=
    ⟨Set.range C.targetComponentOverBase.inclusion.base,
      C.targetComponentOverBase, rfl⟩
  have hkey := Q.sigma_ι_componentInducedCompactQuotientProjection I A K H R U
  have hfold := Q.descendedComponentFold_proj I A K H R
  refine ⟨Limits.Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U ≫
    inv (Q.componentInducedCompactQuotientProjection I A K H R) ≫
      Q.descendedComponentFold H, ?_, ?_⟩
  · calc R.quotient.proj ≫ Limits.Sigma.ι
            (fun _ : H.OrbitComponent => R.quotient.Q) U ≫
          inv (Q.componentInducedCompactQuotientProjection I A K H R) ≫
            Q.descendedComponentFold H
        = (R.quotient.proj ≫ Limits.Sigma.ι
              (fun _ : H.OrbitComponent => R.quotient.Q) U) ≫
            inv (Q.componentInducedCompactQuotientProjection I A K H R) ≫
              Q.descendedComponentFold H := by rw [Category.assoc]
      _ = (Limits.Sigma.ι
              (fun _ : H.OrbitComponent => Q.descendedComponent.carrier) U ≫
            Q.componentInducedCompactQuotientProjection I A K H R) ≫
            inv (Q.componentInducedCompactQuotientProjection I A K H R) ≫
              Q.descendedComponentFold H := by rw [hkey]
      _ = 𝟙 _ := by
            rw [Category.assoc, IsIso.hom_inv_id_assoc]
            simp [descendedComponentFold]
  · calc (Limits.Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U ≫
            inv (Q.componentInducedCompactQuotientProjection I A K H R) ≫
              Q.descendedComponentFold H) ≫ R.quotient.proj
        = Limits.Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U ≫
            inv (Q.componentInducedCompactQuotientProjection I A K H R) ≫
              Q.descendedComponentFold H ≫ R.quotient.proj := by
            simp only [Category.assoc]
      _ = Limits.Sigma.ι (fun _ : H.OrbitComponent => R.quotient.Q) U ≫
            inv (Q.componentInducedCompactQuotientProjection I A K H R) ≫
              Q.componentInducedCompactQuotientProjection I A K H R ≫
                compactQuotientFold H R := by rw [hfold]
      _ = 𝟙 _ := by simp [compactQuotientFold]

/-- **A genuine compact quotient gives a nontrivial Va3 6.2.3 transfer.**

If the compact-quotient projection `𝒞_p ⟶ 𝒞_p/𝒽₀` is not invertible, then
neither is the projection of the target normalization onto the compact level,
i.e. `HasNontrivialTransfer` holds for the assembled source data.  This is the
exact converse of `targetNormalizationCompactQuotientProjection_isIso`, and it
is what the anti-vacuity condition of the transfer proposition needs. -/
theorem targetNormalizationCompactQuotientProjection_not_isIso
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
    {G hcompact hambient hp2}
    (V : Va3Remark3215CompactLevelOpenClosed
      I A K Q H R P hrestrict hEP G hcompact hambient hp2)
    (F : Va3CompactQuotientProFinite I A K Q H R)
    (hR : ¬ IsIso R.quotient.proj) :
    ¬ IsIso (Q.targetNormalizationCompactQuotientProjection
      I A K H R P hrestrict hEP V F) := by
  intro hiso
  refine hR ?_
  haveI : IsIso (Q.componentInducedCompactQuotientProjection I A K H R) := by
    haveI hcomp : IsIso ((Q.targetNormalizationComponentInducedIso
        I A K H R P hrestrict hEP V F).hom ≫
      Q.componentInducedCompactQuotientProjection I A K H R) := hiso
    exact IsIso.of_isIso_comp_left
      (Q.targetNormalizationComponentInducedIso I A K H R P hrestrict hEP V F).hom
      (Q.componentInducedCompactQuotientProjection I A K H R)
  exact Q.isIso_proj_of_componentInducedCompactQuotientProjection_isIso I A K H R

end Va3EffectiveGaloisComponentDescent

end VasiuICM
