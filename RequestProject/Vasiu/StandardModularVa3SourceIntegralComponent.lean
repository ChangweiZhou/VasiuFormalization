import RequestProject.Vasiu.StandardModularVa3ExactComponentComparison

/-!
# Va3 Lemma 6.2.3's field `I` at the fixed modular boundary

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712: after choosing a connected
  component `C` of the target generic Shimura variety and matching it with a
  component of the Hodge-cover side, Vasiu selects the corresponding
  **integral** component `C''_p` of the auxiliary integral canonical model over
  the finite Galois base `Spec E_(p)`, together with the identification of its
  generic fibre with the selected Shimura component.
* `Vasiu_integral_models_streamlined.tex`, §8.1: the same component step in the
  proof of the tame going-up proposition.

In this repository that object is the structure `VasiuICM.Va3SourceIntegralComponent`,
the field `I` of `Va3Lemma623SourceData`.  This module constructs it at the
fixed modular boundary, so that `I` is no longer an input of the modular
production.

What makes the construction possible is that at the fixed modular boundary all
the schemes involved are the one fine level-three modular curve:

* `sourceBase_genericMap_isIso` — the arithmetic generic base map through which
  the auxiliary source model is extended to Va3's Galois base is an isomorphism
  (both its source and its target are `Spec ℚ`);
* `ambientGenericIso`, `ambientGenericIso_over` — hence the generic fibre of the
  base-changed cover model is Va3's cover-side generic object
  `coverGenericOverExtension`, compatibly with the two structure morphisms; the
  identification is the base change of the generic-fibre identification carried
  by the cover integral canonical model;
* `connectedSpace_sourceModel` — if the cover model is connected, so is its
  (trivial) base change to Va3's Galois base, hence the whole scheme is its
  unique connected component, which is Va3's `C''_p`;
* `sourceIntegralComponent` — the resulting `Va3SourceIntegralComponent`, for
  any component comparison `C`: the component identification is the restriction
  of the ambient one, both inclusions being isomorphisms at this boundary.

Honest scope: as everywhere at this boundary, the identification of the
cover-side generic object with the fine level-three modular scheme comes from
the level-blindness of the fixed interpretation, recorded in
`StandardModularFixedBoundaryLevelAudit`; nothing here re-proves the classical
comparison of two different Shimura data.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry Limits

namespace VasiuICM
namespace StandardModularVa3SourceIntegralComponent

open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularVa3K0Clause StandardModularLevelThreeGenericComponent
open StandardModularFixedGenericK0Components

/-! ## 1. A uniqueness lemma for morphisms into `Spec ℚ` -/

/-- **Two morphisms into `Spec ℚ` out of a scheme isomorphic to `Spec ℚ`
coincide.**  A ring homomorphism out of `ℚ` is unique, so `Spec ℚ` is a
terminal object among the schemes isomorphic to it. -/
theorem hom_eq_of_iso_specRat {X : Scheme.{0}} (σ : X ≅ Spec (CommRingCat.of ℚ))
    (a b : X ⟶ Spec (CommRingCat.of ℚ)) : a = b := by
  have h : σ.inv ≫ a = σ.inv ≫ b := hom_to_specRat_unique inferInstance _ _
  exact (cancel_epi σ.inv).mp h

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]
variable {Lb : GoodEmbeddingBoundary}
variable (D : CorrectedPreabelianTransferData p hp boundary Lb
  (modularModelGeometryBoundary p hp))
variable [IsDomain D.targetPrime.localRing]
variable [IsIso D.coverAllLevel.proj]

/-- Va3's reflex-generated Galois base at the modular indices: the trivial one. -/
local notation "E₀" => trivialGaloisBase D.targetPrime.localRing

/-! ## 2. The generic base maps at the fixed boundary -/

omit [Fact p.Prime] [IsDomain D.targetPrime.localRing] in
/-- **The arithmetic generic base map along which Va3's auxiliary source model
is extended is an isomorphism at the fixed modular boundary**: its source and
its target are both the arithmetic generic base at the modular reflex prime,
i.e. `Spec ℚ`. -/
theorem arithmeticBaseMap_genericMap_isIso (hbase : D.basePrime = basePrime p hp) :
    IsIso D.arithmeticBaseMap.genericMap := by
  obtain ⟨-, σt, -⟩ := exists_iso_modularGeneric p hp D.targetPrime
    ((StandardModularVa3Arithmetic.targetPrime_eq D).trans hbase)
  obtain ⟨-, σb, -⟩ := exists_iso_modularGeneric p hp D.basePrime hbase
  exact isIso_of_iso_specRat σt σb _

omit [Fact p.Prime] in
/-- The composite source-base generic map of the trivial Galois base is the
arithmetic generic base map itself, hence an isomorphism. -/
theorem sourceBase_genericMap_isIso (hbase : D.basePrime = basePrime p hp) :
    IsIso (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap := by
  obtain ⟨-, σt, -⟩ := exists_iso_modularGeneric p hp D.targetPrime
    ((StandardModularVa3Arithmetic.targetPrime_eq D).trans hbase)
  obtain ⟨-, σb, -⟩ := exists_iso_modularGeneric p hp D.basePrime hbase
  exact isIso_of_iso_specRat σt σb _

/-! ## 3. The ambient generic-fibre identification -/

/-- The generic-fibre identification carried by the cover integral canonical
model of the transfer datum. -/
def coverGenericIso :
    ICMGeometry.genericFibre D.coverAllLevel.structureMorphism ≅
      D.coverGenericShimuraVariety.carrier :=
  ICMGeometry.genericFibreMapIso (asIso D.coverAllLevel.proj)
    (show D.coverAllLevel.proj ≫ D.coverModel.structureMorphism =
      D.coverAllLevel.structureMorphism from rfl) ≪≫ D.coverGenericIso

omit [Fact p.Prime] [IsDomain D.targetPrime.localRing] in
/-- The cover-model generic-fibre identification is an identification of
`K`-schemes. -/
theorem coverGenericIso_over :
    (coverGenericIso D).hom ≫ D.coverGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct D.coverAllLevel.structureMorphism := by
  simp only [coverGenericIso, Iso.trans_hom, Category.assoc,
    D.coverModel_isSmoothIntegralModel.genericIso_over]
  exact ICMGeometry.genericFibreMap_struct D.coverAllLevel.proj rfl

/-- The base change of the cover-model generic-fibre identification to Va3's
Galois base. -/
def sourceAmbientIso :
    ICMGeometry.genericFibre (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism ≅
      pullback D.coverGenericShimuraVariety.structureMorphism
        (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap :=
  ICMBaseChange.baseChangeGenericIso (Va3FiniteGaloisBase.sourceBase (D := D) E₀)
    (coverGenericIso D) (coverGenericIso_over D)

omit [Fact p.Prime] in
theorem sourceAmbientIso_over :
    (sourceAmbientIso D).hom ≫
        pullback.snd D.coverGenericShimuraVariety.structureMorphism
          (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap =
      ICMGeometry.genericFibreStruct
        (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism :=
  ICMBaseChange.baseChangeGenericIso_over _ _ _

omit [Fact p.Prime] in
/-- **The cover-side generic object of Va3's descent datum is the base change
of the cover generic Shimura variety along the source arithmetic base map.**

Both are the fine level-three modular scheme over `Spec ℚ`, base changed along
isomorphisms of arithmetic generic bases; the isomorphism is compatible with
the two structure morphisms over Va3's Galois generic base. -/
theorem exists_coverGenericComparison (hbase : D.basePrime = basePrime p hp) :
    ∃ Φ : pullback D.coverGenericShimuraVariety.structureMorphism
          (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap ≅
        Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀,
      Φ.hom ≫ Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀ =
        pullback.snd D.coverGenericShimuraVariety.structureMorphism
          (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap := by
  haveI := sourceBase_genericMap_isIso D hbase
  haveI := genericBaseMap_isIso D hbase
  obtain ⟨ψ₁, σB, h₁⟩ := exists_iso_modularGeneric p hp D.basePrime hbase
  obtain ⟨ψ₂, σC, h₂⟩ := exists_iso_modularGeneric p hp D.coverPrime hbase
  obtain ⟨-, σT, -⟩ := exists_iso_modularGeneric p hp D.targetPrime
    ((StandardModularVa3Arithmetic.targetPrime_eq D).trans hbase)
  set k₁ := (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap with hk₁
  set f₁ := D.coverGenericShimuraVariety.structureMorphism with hf₁
  set fc := D.coverGenericShimuraVarietyAtCoverPrime.structureMorphism with hfc
  set w := D.targetToCoverFiniteMap.genericBaseMap with hw
  set s : ICMGeometry.genericBase D.basePrime.localRing ≅
      ICMGeometry.genericBase D.targetPrime.localRing := (asIso k₁).symm with hs
  set α : D.coverGenericShimuraVariety.carrier ≅ pullback fc w :=
    ψ₁.trans (ψ₂.symm.trans (pullbackIsoOfIsIsoRight fc w)) with hα
  have hk : k₁ ≫ s.hom
      = (trivialGaloisBase D.targetPrime.localRing).base.genericMap := by
    show k₁ ≫ inv k₁ = 𝟙 _
    simp
  have hf : f₁ ≫ s.hom = α.hom ≫ pullback.snd fc w := by
    apply (cancel_mono σT.hom).mp
    have hsT : s.hom ≫ σT.hom = σB.hom := hom_eq_of_iso_specRat σB _ _
    have hwT : inv w ≫ σT.hom = σC.hom := hom_eq_of_iso_specRat σC _ _
    have h₂' : fc ≫ σC.hom = ψ₂.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ
        StandardModularFineLevelThreeScheme.CoordinateRing)) := h₂
    have hright : α.hom ≫ pullback.snd fc w = ψ₁.hom ≫ ψ₂.inv ≫ fc ≫ inv w := by
      simp [hα, pullbackIsoOfIsIsoRight, Category.assoc]
    calc (f₁ ≫ s.hom) ≫ σT.hom = f₁ ≫ (s.hom ≫ σT.hom) := by rw [Category.assoc]
      _ = f₁ ≫ σB.hom := by rw [hsT]
      _ = ψ₁.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ
            StandardModularFineLevelThreeScheme.CoordinateRing)) := h₁
      _ = ψ₁.hom ≫ ψ₂.inv ≫ (fc ≫ σC.hom) := by rw [h₂']; simp
      _ = ψ₁.hom ≫ ψ₂.inv ≫ fc ≫ (inv w ≫ σT.hom) := by rw [hwT]
      _ = (α.hom ≫ pullback.snd fc w) ≫ σT.hom := by rw [hright]; simp
  exact ⟨pullbackIsoOfIsoSquare α s hf hk, pullbackIsoOfIsoSquare_hom_snd α s hf hk⟩

/-- The comparison isomorphism of `exists_coverGenericComparison`. -/
def coverGenericComparison (hbase : D.basePrime = basePrime p hp) :
    pullback D.coverGenericShimuraVariety.structureMorphism
        (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap ≅
      Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀ :=
  Classical.choose (exists_coverGenericComparison D hbase)

omit [Fact p.Prime] in
theorem coverGenericComparison_hom_snd (hbase : D.basePrime = basePrime p hp) :
    (coverGenericComparison D hbase).hom ≫
        Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀ =
      pullback.snd D.coverGenericShimuraVariety.structureMorphism
        (Va3FiniteGaloisBase.sourceBase (D := D) E₀).genericMap :=
  Classical.choose_spec (exists_coverGenericComparison D hbase)

/-- **The ambient generic-fibre identification required by Va3's integral
component.**

The generic fibre of the auxiliary source model over Va3's Galois base is the
scalar-extended Hodge-cover generic Shimura variety. -/
def ambientGenericIso (hbase : D.basePrime = basePrime p hp) :
    ICMGeometry.genericFibre (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism ≅
      Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀ :=
  (sourceAmbientIso D).trans (coverGenericComparison D hbase)

omit [Fact p.Prime] in
/-- The ambient identification is an identification over Va3's Galois generic
base. -/
theorem ambientGenericIso_over (hbase : D.basePrime = basePrime p hp) :
    (ambientGenericIso D hbase).hom ≫
        Va3FiniteGaloisBase.coverGenericOverExtensionStruct (D := D) E₀ =
      ICMGeometry.genericFibreStruct
        (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism := by
  rw [ambientGenericIso, Iso.trans_hom, Category.assoc,
    coverGenericComparison_hom_snd D hbase, sourceAmbientIso_over D]

/-! ## 4. The integral component -/

omit [Fact p.Prime] in
/-- **The auxiliary source model over Va3's trivial Galois base is connected
whenever the cover model is.**  The base change is taken along an isomorphism
of arithmetic bases. -/
theorem connectedSpace_sourceModel [ConnectedSpace D.coverModel.carrier] :
    ConnectedSpace (Va3FiniteGaloisBase.sourceModel (D := D) E₀).carrier := by
  haveI := StandardModularVa3Arithmetic.arithmeticBaseMap_isIso D
  haveI : IsIso (Va3FiniteGaloisBase.sourceBase (D := D) E₀).baseMap := by
    have h : (Va3FiniteGaloisBase.sourceBase (D := D) E₀).baseMap
        = D.arithmeticBaseMap.baseMap := Category.id_comp _
    rw [h]
    infer_instance
  haveI : ConnectedSpace D.coverAllLevel.carrier :=
    connectedSpace_of_schemeIso (asIso D.coverAllLevel.proj).symm
  exact connectedSpace_of_schemeIso
    (pullbackIsoOfIsIsoRight D.coverAllLevel.structureMorphism
      (Va3FiniteGaloisBase.sourceBase (D := D) E₀).baseMap)

/-- **Va3 6.2.3's integral component `C''_p` at the fixed modular boundary.**

The auxiliary source model is connected, so the whole scheme is its unique
connected component; the ambient generic-fibre identification is
`ambientGenericIso`, and the component identification is its restriction, both
component inclusions being isomorphisms. -/
def sourceIntegralComponent (hbase : D.basePrime = basePrime p hp)
    [ConnectedSpace D.coverModel.carrier]
    (x : (Va3FiniteGaloisBase.sourceModel (D := D) E₀).carrier)
    (C : Va3GenericComponentComparison D E₀) :
    Va3SourceIntegralComponent D E₀ C := by
  haveI := connectedSpace_sourceModel D
  haveI : ConnectedSpace (Va3FiniteGaloisBase.coverGenericOverExtension (D := D) E₀) :=
    connectedSpace_coverGenericOverExtension D hbase
  haveI : IsIso C.coverComponent.inclusion :=
    isIso_of_isOpenImmersion_of_range_eq_connectedComponent C.coverComponent.inclusion
      C.coverComponent.point C.coverComponent.range_eq_connectedComponent
  exact
    { sourceComponent := wholeSchemeComponent _ x
      ambientGenericIso := ambientGenericIso D hbase
      ambientGenericIso_over := ambientGenericIso_over D hbase
      genericIso := (ICMGeometry.genericFibreMapIso (Iso.refl _) rfl).trans
        ((ambientGenericIso D hbase).trans (asIso C.coverComponent.inclusion).symm)
      genericIso_ambient := by
        simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id,
          Category.comp_id]
        rfl
      sourceComponent_smooth := by
        haveI : Smooth D.coverModel.structureMorphism := D.coverModel_isSmoothIntegralModel.smooth
        haveI : Smooth D.coverAllLevel.structureMorphism := by
          change Smooth (D.coverAllLevel.proj ≫ D.coverModel.structureMorphism)
          infer_instance
        haveI : Smooth (Va3FiniteGaloisBase.sourceModel (D := D) E₀).structureMorphism :=
          ICMBaseChange.baseChange_smooth _ _ inferInstance
        change Smooth ((wholeSchemeComponent _ x).inclusion ≫ _)
        infer_instance }

end StandardModularVa3SourceIntegralComponent

/-! ## 5. Evaluation at the exact modular production index -/

namespace M1Production

open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularVa3SourceIntegralComponent StandardModularVa3K0Clause
open StandardModularIntegralLevelThreeProduction

variable {p : ℕ} {hp : p.Prime}

/-- **The cover model of the fixed modular transfer datum is connected.**

It is the constructed relative normalization of Va3 6.1.2, which at the fixed
modular boundary is isomorphic to the integral fine level-three model
(`StandardModularCoverNormalizationTrivial.isIso_coverNormalizationMorphism`);
that model is the spectrum of the level-three coordinate algebra, which is a
domain for `p ≥ 5`. -/
theorem connectedSpace_fixedModularCoverModel (five_le_p : 5 ≤ p)
    (hEP : Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)) :
    ConnectedSpace (fixedModularTransferData five_le_p hEP).coverModel.carrier := by
  haveI := (StandardModularLevelThreeIntegrallyClosed.modular_isIntegrallyClosed_coordinateRing
    p hp five_le_p).1
  haveI : ConnectedSpace ((modularIntegralLevelThreeModel p hp).carrier : Scheme.{0}) :=
    StandardModularFixedModelBoundary.connectedSpace_Spec_of_isDomain _
  haveI := StandardModularCoverNormalizationTrivial.isIso_coverNormalizationMorphism
    (p := p) (hp := hp) five_le_p (fixedModularBaseModel_isICM five_le_p hEP)
  exact connectedSpace_of_schemeIso
    (asIso (coverNormalizationMorphism (modularModelGeometryBoundary p hp) five_le_p
      (modularIntegralLevelThreeModel p hp)
      (fixedModularBaseModel_isICM five_le_p hEP))).symm

/-- **Va3 Lemma 6.2.3's field `I` at the exact modular production index.**

This is `sourceIntegralComponent` evaluated at
`M1Production.fixedModularTransferData` and at the constructed component
comparison `fixedModularVa3ComponentComparison`: Va3's integral component
`C''_p` and both of its generic-fibre identifications are constructed, not
supplied.

As everywhere in the fixed modular production, the transfer datum itself is
formed from the classical extension-property input `hEP`; that input is the
one recorded as unsatisfiable at a single finite level in
`StandardModularLevelThreeNoExtensionProperty`.  The mathematical content of
this module is therefore the index-free
`StandardModularVa3SourceIntegralComponent.sourceIntegralComponent`, which
applies to every transfer datum over the fixed boundary with connected cover
model. -/
noncomputable def fixedModularVa3SourceIntegralComponent (five_le_p : 5 ≤ p)
    (hEP : Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)) :
    Va3SourceIntegralComponent (fixedModularTransferData five_le_p hEP)
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
        (fixedModularTransferData five_le_p hEP))
      (fixedModularVa3ComponentComparison five_le_p hEP) :=
  letI : Fact p.Prime := ⟨hp⟩
  haveI := connectedSpace_fixedModularCoverModel five_le_p hEP
  haveI := connectedSpace_sourceModel (D := fixedModularTransferData five_le_p hEP)
  sourceIntegralComponent _ (fixedModularTransferData_basePrime five_le_p hEP)
    (Classical.arbitrary _) _

/-- **The Va3 6.2.3 source-data producer at the fixed modular boundary with `C`
and `I` supplied internally.**

Compared with `fixedModularVa3SourceDataProducerExactC`, the integral-component
field `I` is no longer an argument.  At the exact production index the fields
`E`, `A`, `C`, `I`, `hrestrict` and `hp2` of `Va3Lemma623SourceData` are
therefore all theorems. -/
noncomputable def fixedModularVa3SourceDataProducerExactCI (five_le_p : 5 ≤ p)
    (hEP : Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)) :=
  StandardModularVa3SourceExtensionData.fixedModularVa3Lemma623SourceData
    (fixedModularTransferData five_le_p hEP) five_le_p
    (fixedModularTransferData_baseEP five_le_p hEP)
    (fixedModularVa3ComponentComparison five_le_p hEP)
    (fixedModularVa3SourceIntegralComponent five_le_p hEP)

end M1Production

end VasiuICM
