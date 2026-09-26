import RequestProject.Conditional.Va3ComponentNormalization
import RequestProject.Conditional.GenericFibreQuotientComparison
import RequestProject.Conditional.GenericFibreFaithfullyFlat

/-!
# The compact-level generic map is an isomorphism when the descended ambient
map is a quotient

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the compact-level object `𝒞_p/𝒽₀` and
  its morphism to the ambient integral model `M_{O_(v₂)}`.
* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement, a quotient by the
  order-two deck symmetry.
* `Va3_src/Va3_2003.tex`, 3.2.14: the compact-level generic map is an open and
  closed immersion; it is an isomorphism onto the selected ambient component
  once the residual deck symmetry has been quotiented out.

## What is proved here

Everything in this file is general: no modular index is involved.

* `genericFibreMap_descendedToAmbient_eq` — the generic fibre of the
  Mumford-descended ambient morphism `𝒞_p ⟶ M_{O_(v₂)}` is, up to the two
  canonical isomorphisms, the boundary's generic Shimura functoriality
  morphism restricted to the selected component.
* `isIso_genericFibreMap_compactQuotientToAmbient` — **the comparison
  theorem**: if the generic fibre of the descended ambient morphism is a
  quotient by an integral automorphism `σ` of `𝒞_p` (the deck involution),
  if the compact-level projection coequalizes `σ` and is faithfully flat, then
  the generic fibre of the compact-level morphism `𝒞_p/𝒽₀ ⟶ M_{O_(v₂)}` is an
  isomorphism.  Both comparison maps come from the two universal properties
  and are mutually inverse (`QuotientComparison.isIso_of_quotient_of_epi`).
* `translatedCompactQuotientToAmbient_eq_comp`,
  `isIso_genericFibreMap_translatedCompactQuotientToAmbient` — the same for
  each ambient Hecke translate, which differs from the untranslated morphism
  by an automorphism of the ambient model.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM

universe v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QuotientComparison

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}

namespace Va3EffectiveGaloisComponentDescent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- The canonical generic-fibre identification of the ambient model with the
base change of the base generic Shimura variety, as used inside
`CorrectedPreabelianTransferData.targetGenericToBaseChange`. -/
def ambientGenericIso :
    ICMGeometry.genericFibre D.baseModelOverTargetPrime.structureMorphism ≅
      Limits.pullback D.baseGenericShimuraVariety.structureMorphism D.genericBaseMap :=
  ICMBaseChange.baseChangeGenericIso D.arithmeticBaseMap
    (Classical.choose D.baseModel_isFiniteLevelOfICM.1)
    (Classical.choose_spec D.baseModel_isFiniteLevelOfICM.1).genericIso_over

/-- The generic-to-model morphism of the transfer datum is the boundary's
functoriality morphism followed by the ambient generic identification and the
generic-fibre projection.  This is the definition of
`targetGenericToBaseChange`, recorded as an equation. -/
theorem targetGenericToBaseChange_hom_eq (F : D.TargetGenericFunctoriality) :
    (D.targetGenericToBaseChange F).hom =
      F.hom ≫ (ambientGenericIso (D := D)).inv ≫
        ICMGeometry.genericFibreProj D.baseModelOverTargetPrime.structureMorphism := rfl

/-- The ambient generic identification is compatible with the structure
morphisms. -/
theorem ambientGenericIso_inv_struct :
    (ambientGenericIso (D := D)).inv ≫
        ICMGeometry.genericFibreStruct D.baseModelOverTargetPrime.structureMorphism =
      Limits.pullback.snd D.baseGenericShimuraVariety.structureMorphism D.genericBaseMap := by
  change (ambientGenericIso (D := D)).inv ≫ ICMGeometry.genericFibreStruct
      (ICMBaseChange.baseChangeStruct D.arithmeticBaseMap
        D.baseModel.structureMorphism) =
    Limits.pullback.snd D.baseGenericShimuraVariety.structureMorphism
      D.arithmeticBaseMap.genericMap
  rw [← ICMBaseChange.baseChangeGenericIso_over D.arithmeticBaseMap
    (Classical.choose D.baseModel_isFiniteLevelOfICM.1)
    (Classical.choose_spec D.baseModel_isFiniteLevelOfICM.1).genericIso_over]
  simp [ambientGenericIso]

/-- **The generic fibre of the Mumford-descended ambient morphism.**

Up to the descended generic comparison on the source and the canonical ambient
generic identification on the target, the generic fibre of
`𝒞_p ⟶ M_{O_(v₂)}` is the inclusion of the selected component followed by
Deligne's generic Shimura functoriality morphism. -/
theorem genericFibreMap_descendedToAmbient_eq
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent (I.galoisComponentDescentDatum A K)) :
    ICMGeometry.genericFibreMap (Q.descendedToAmbient I A K)
        (Q.descendedToAmbient_over I A K) =
      (Q.descendedTargetGenericComparison I A K).hom ≫
        C.targetComponentOverBase.inclusion ≫
        D.targetGenericFunctoriality.hom ≫ (ambientGenericIso (D := D)).inv := by
  apply ICMGeometry.genericFibre_hom_ext
  · rw [ICMGeometry.genericFibreMap_proj]
    have h := Q.descendedTargetGenericComparison_toAmbient I A K
    rw [targetGenericToBaseChange_hom_eq D.targetGenericFunctoriality] at h
    simp only [Category.assoc] at h ⊢
    exact h.symm
  · rw [ICMGeometry.genericFibreMap_struct]
    have hcom := D.targetGenericFunctoriality.commutes
    have hover := Q.descendedTargetGenericComparison_over I A K
    simp only [Category.assoc]
    rw [ambientGenericIso_inv_struct (D := D), hcom]
    exact hover.symm

/-- The untranslated compact-quotient morphism is a morphism over the target
reflex-prime base. -/
theorem compactQuotientToAmbient_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP) :
    Q.compactQuotientToAmbient I A K H R P hrestrict hEP ≫
        D.baseModelOverTargetPrime.structureMorphism =
      R.quotient.structMor := by
  apply R.quotient.isQuotient.hom_ext
  rw [Q.projection_compactQuotientToAmbient_assoc I A K H R P hrestrict hEP,
    R.projection_over]
  exact Q.descendedToAmbient_over I A K

/-! ## The comparison theorem -/

/-- **The compact-level generic morphism is an isomorphism.**

Hypotheses (all discharged at the modular production index):

* `sigma` is an automorphism of the Mumford-descended component over the
  target reflex base — the order-two deck symmetry of [Va3, §3.2.7(2)];
* the compact-level projection `𝒞_p ⟶ 𝒞_p/𝒽₀` coequalizes `sigma`;
* the projection is faithfully flat (it is a pro-étale cover);
* the generic fibre of the descended ambient morphism is a quotient by the
  generic fibre of `sigma`.

The conclusion is that the generic fibre of `𝒞_p/𝒽₀ ⟶ M_{O_(v₂)}` is an
isomorphism: both comparison morphisms are produced by the two universal
properties, and they are mutually inverse. -/
theorem isIso_genericFibreMap_compactQuotientToAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    {sigma : Q.descendedComponent.carrier ⟶ Q.descendedComponent.carrier}
    (hsigma : sigma ≫ Q.descendedComponent.structureMorphism =
      Q.descendedComponent.structureMorphism)
    (hinv : sigma ≫ R.quotient.proj = R.quotient.proj)
    (hflat : Flat R.quotient.proj) (hsurj : Surjective R.quotient.proj)
    (hquot : IsQuotientBy (ICMGeometry.genericFibreMap sigma hsigma)
      (ICMGeometry.genericFibreMap (Q.descendedToAmbient I A K)
        (Q.descendedToAmbient_over I A K))) :
    IsIso (ICMGeometry.genericFibreMap
      (Q.compactQuotientToAmbient I A K H R P hrestrict hEP)
      (Q.compactQuotientToAmbient_over I A K H R P hrestrict hEP)) := by
  haveI : Epi (ICMGeometry.genericFibreMap R.quotient.proj
      (R.quotient.proj_structMor)) :=
    ICMGeometry.epi_genericFibreMap _ _ hflat hsurj
  refine isIso_of_quotient_of_epi (tau := ICMGeometry.genericFibreMap sigma hsigma)
    (pi := ICMGeometry.genericFibreMap R.quotient.proj R.quotient.proj_structMor)
    hquot ?_ ?_
  · rw [← ICMGeometry.genericFibreMap_comp sigma hsigma R.quotient.proj
      R.quotient.proj_structMor]
    exact ICMGeometry.genericFibreMap_congr _ _ hinv
  · rw [← ICMGeometry.genericFibreMap_comp R.quotient.proj R.quotient.proj_structMor
      (Q.compactQuotientToAmbient I A K H R P hrestrict hEP)
      (Q.compactQuotientToAmbient_over I A K H R P hrestrict hEP)]
    exact ICMGeometry.genericFibreMap_congr _ _
      (Q.projection_compactQuotientToAmbient I A K H R P hrestrict hEP)

/-- Each translated compact-quotient morphism is the untranslated one followed
by the ambient Hecke automorphism attached to the translating element. -/
theorem translatedCompactQuotientToAmbient_eq_comp
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    (U : H.OrbitComponent) :
    Q.translatedCompactQuotientToAmbient I A K H R P hrestrict hEP U =
      Q.compactQuotientToAmbient I A K H R P hrestrict hEP ≫
        (P.baseIntegralAction hrestrict hEP
          (P.finiteAdelicMap
            (Va3TargetComponentStabilizerData.translatingElement H U))).toHom := by
  apply R.quotient.isQuotient.hom_ext
  rw [Q.projection_translatedCompactQuotientToAmbient I A K H R P hrestrict hEP U,
    ← Category.assoc, Q.projection_compactQuotientToAmbient I A K H R P hrestrict hEP]
  rfl

/-- **The translated compact-level generic morphism is an isomorphism**, under
the same hypotheses: translation is by an automorphism of the ambient model. -/
theorem isIso_genericFibreMap_translatedCompactQuotientToAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C)
    (R : Va3TargetComponentCompactQuotientData I A K Q H)
    (P : Va3FiniteAdelicMapCompatibility D E C H)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP)
    {sigma : Q.descendedComponent.carrier ⟶ Q.descendedComponent.carrier}
    (hsigma : sigma ≫ Q.descendedComponent.structureMorphism =
      Q.descendedComponent.structureMorphism)
    (hinv : sigma ≫ R.quotient.proj = R.quotient.proj)
    (hflat : Flat R.quotient.proj) (hsurj : Surjective R.quotient.proj)
    (hquot : IsQuotientBy (ICMGeometry.genericFibreMap sigma hsigma)
      (ICMGeometry.genericFibreMap (Q.descendedToAmbient I A K)
        (Q.descendedToAmbient_over I A K)))
    (U : H.OrbitComponent) :
    IsIso (ICMGeometry.genericFibreMap
      (Q.translatedCompactQuotientToAmbient I A K H R P hrestrict hEP U)
      (Q.translatedCompactQuotientToAmbient_over I A K H R P hrestrict hEP U)) := by
  haveI := Q.isIso_genericFibreMap_compactQuotientToAmbient I A K H R P hrestrict hEP
    hsigma hinv hflat hsurj hquot
  set act := (P.baseIntegralAction hrestrict hEP
    (P.finiteAdelicMap (Va3TargetComponentStabilizerData.translatingElement H U))) with hact
  have hdecomp := Q.translatedCompactQuotientToAmbient_eq_comp I A K H R P hrestrict hEP U
  have hover : act.toHom ≫ D.baseModelOverTargetPrime.structureMorphism =
      D.baseModelOverTargetPrime.structureMorphism := FiniteLevel.AutOver.toHom_over act
  have hcongr : ICMGeometry.genericFibreMap
        (Q.translatedCompactQuotientToAmbient I A K H R P hrestrict hEP U)
        (Q.translatedCompactQuotientToAmbient_over I A K H R P hrestrict hEP U) =
      ICMGeometry.genericFibreMap (Q.compactQuotientToAmbient I A K H R P hrestrict hEP)
          (Q.compactQuotientToAmbient_over I A K H R P hrestrict hEP) ≫
        ICMGeometry.genericFibreMap act.toHom hover := by
    rw [← ICMGeometry.genericFibreMap_comp]
    exact ICMGeometry.genericFibreMap_congr _ _ hdecomp
  rw [hcongr]
  haveI : IsIso (ICMGeometry.genericFibreMap act.toHom hover) := by
    have : ICMGeometry.genericFibreMap act.toHom hover =
        (ICMGeometry.genericFibreMapIso (FiniteLevel.AutOver.toIso act) hover).hom := rfl
    rw [this]
    infer_instance
  infer_instance

end Va3EffectiveGaloisComponentDescent

end VasiuICM
