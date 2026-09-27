import RequestProject.Vasiu.StandardModularActualProduction

/-!
# Va3 6.2.3's field `K`: the generic-fibre projection equation, proved

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the base-change compatibility of the
  selected integral component `C''_p`, whose remaining content after
  `StandardModularVa3BaseChangeCompatibility` is a single equation in `𝓜`.
* `Va3_src/Va3_2003.tex`, 6.1.2: the Hodge-cover model `𝓜₁` and the
  normalization morphism `ν : 𝓜₁ → 𝓜`.
* `Va3_src/Va3_2003.tex`, §2.4: Deligne functoriality of generic Shimura
  varieties along a finite map of Shimura quadruples.

## What this module does

`StandardModularVa3BaseChangeCompatibility.va3BaseChangeCompatibilityK` reduced
Va3 6.2.3's field `K` at the actual production carrier to one naturality
equation: on the generic fibre of `C''_p`, the Hodge-cover normalization
`ν : 𝓜₁ → 𝓜` agrees with the component comparison followed by Deligne's generic
Shimura functoriality morphism into the base model.  That equation was the
wiring input `hproj`.

It is now a theorem, `ActualModularProductionInput.va3WiringInputs_hproj`, with
no caller input.  What made it unprovable before is that the generic
identification of the Hodge-cover model used by the integral component came from
an existential integral-canonical-model witness, so it was pinned only up to an
automorphism of the generic Shimura variety, whereas
`CoverModelPresentation.factorization` speaks about the presentation's own
generic identification.  Since `StandardModularActualProduction` builds the
integral component from `ActualModularProductionInput.coverGenericIso` — the
presentation's identification, transported to the constructed normalization —
the two sides now refer to one and the same datum, and the equation can be
computed.

The computation is organised as follows.

* `familyBaseChangeMap_hom_fst` and the `MapComp` lemmas — the `𝓦`-coordinate of
  Deligne functoriality at the actual boundary is the underlying family map, and
  those family maps compose: toric-target → Hodge-cover → adjoint.
* `ActualModularProductionInput.sigmaTC` and
  `sigma_comp_coverToBaseModelHom` — consequently the toric-target-to-cover
  comparison `σ`, followed by Va3's generic-to-model morphism, is the
  toric-target generic-to-model morphism of the transfer carrier.
* `comparison_iso_inv`, `coverComponent_inclusion`,
  `targetComponent_inclusion_fst`,
  `genericComparisonOverExtension_comp_canonical_inv` — the component machinery
  of Va3 6.2.3's field `C` at the trivial reflex-generated Galois base is
  transparent: the comparison is the identity, the cover component is the target
  component transported along the base-changed Deligne morphism, and the target
  component inclusion splits the pullback along the identity base map.
* `keyA`, `keyB`, `keyC` — the three steps of the computation.
* `va3WiringInputs_hproj` — the equation itself.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericPackage StandardModularActualGenericBoundary
open StandardModularVa3GenericBoundaryComponent
open StandardModularActualCoverNormalization
open StandardModularActualExactPresentation

namespace StandardModularActualProductionProjection

variable {p : ℕ} {hp : p.Prime}

/-! ## 1. The `𝓦`-coordinate of Deligne functoriality at the actual boundary -/

theorem transportBaseChangeMap_hom_fst {E F : ReflexNumberField}
    {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F} {X : GenericShimuraVariety E v}
    {Y : GenericShimuraVariety F w}
    {b b' : ICMGeometry.genericBase w.localRing ⟶ ICMGeometry.genericBase v.localRing}
    (hb : b = b') (G : GenericShimuraBaseChangeMap X Y b) :
    (transportBaseChangeMap hb G).hom ≫ pullback.fst X.structureMorphism b' =
      G.hom ≫ pullback.fst X.structureMorphism b := by
  cases hb
  rfl

theorem morphismBaseChangeMap_hom_fst {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (A B : GenericShimuraVariety E v) (φ : B.carrier ⟶ A.carrier)
    (hφ : φ ≫ A.structureMorphism = B.structureMorphism) (hint : IsIntegralHom φ) :
    (morphismBaseChangeMap A B φ hφ hint).hom ≫
        pullback.fst A.structureMorphism (𝟙 (ICMGeometry.genericBase v.localRing)) = φ := by
  show pullback.lift φ B.structureMorphism _ ≫ _ = _
  simp

theorem familyBaseChangeMap_hom_fst {E : ReflexNumberField}
    (Pf : (u : ReflexPrimeDatum E) → GSVMapFamily E u) (X Y : boundary.Datum)
    (hallow : DatumMapAllowed Y X)
    {v w : ReflexPrimeDatum E} (h : E.field ≤ E.field) (hlo : v.LiesOver h w) :
    (familyBaseChangeMap Pf X Y hallow h hlo).hom ≫
        pullback.fst ((Pf v).obj X).structureMorphism
          (Spec.map (CommRingCat.ofHom (ReflexPrimeDatum.fractionRingHom hlo))) =
      eqToHom (congrArg (fun u => ((Pf u).obj Y).carrier)
        (primeDatum_eq_of_liesOver h hlo).symm) ≫ (Pf v).map Y X hallow := by
  have he : v = w := primeDatum_eq_of_liesOver h hlo
  subst he
  have hb := (specMap_fractionRingHom_self hlo).symm
  show (transportBaseChangeMap hb
    (morphismBaseChangeMap ((Pf v).obj X) ((Pf v).obj Y) ((Pf v).map Y X hallow)
      ((Pf v).map_over Y X hallow) ((Pf v).map_integral Y X hallow))).hom ≫ _ = _
  rw [transportBaseChangeMap_hom_fst, morphismBaseChangeMap_hom_fst]
  simp


/-- **The composition law for a datum-indexed family of generic Shimura
varieties**: the toric-target-to-cover map followed by the cover-to-adjoint map
is the toric-target-to-adjoint map. -/
def MapComp {E : ReflexNumberField} {w : ReflexPrimeDatum E} (F : GSVMapFamily E w) : Prop :=
  ∀ (h₁ : DatumMapAllowed .target .cover) (h₂ : DatumMapAllowed .cover .adjoint)
    (h₃ : DatumMapAllowed .target .adjoint),
    F.map .target .cover h₁ ≫ F.map .cover .adjoint h₂ = F.map .target .adjoint h₃

theorem mapComp_transport {E F : ReflexNumberField} (h : E = F) {w : ReflexPrimeDatum E}
    {u : ReflexPrimeDatum F} (hw : HEq w u) (Pk : GSVMapFamily F u) (hPk : MapComp Pk) :
    MapComp (GSVMapFamily.transport h hw Pk) := by
  subst h
  cases hw
  exact hPk

theorem mapComp_constantMapFamily {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    (V : GenericShimuraVariety E w)
    (hV : V.testClass = ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing) :
    MapComp (constantMapFamily V hV) := by
  intro h₁ h₂ h₃
  simp [constantMapFamily]

theorem mapComp_packageFamily (P : ModularGenericPackage p hp) :
    MapComp (packageFamily P) := by
  intro h₁ h₂ h₃
  rfl

theorem mapComp_familyAt (P : ModularGenericPackage p hp) (E : ReflexNumberField)
    (w : ReflexPrimeDatum E) : MapComp (familyAt P E w) := by
  unfold familyAt
  split_ifs with hcond
  · exact mapComp_transport hcond.1 hcond.2 _ (mapComp_packageFamily P)
  · exact mapComp_constantMapFamily _ _

open ICMBaseChange in
theorem baseChangeGenericIso_inv_proj {O O' : Type} [CommRing O] [CommRing O']
    (Bm : ICMBaseChange.ArithmeticBaseMap O O') {M X : Scheme.{0}}
    {f : M ⟶ ICMGeometry.baseScheme O} {xK : X ⟶ ICMGeometry.genericBase O}
    (e : ICMGeometry.genericFibre f ≅ X) (he : e.hom ≫ xK = ICMGeometry.genericFibreStruct f) :
    (ICMBaseChange.baseChangeGenericIso Bm e he).inv ≫
        ICMGeometry.genericFibreProj (ICMBaseChange.baseChangeStruct Bm f) ≫
          ICMBaseChange.baseChangeProj Bm f =
      pullback.fst xK Bm.genericMap ≫ e.inv ≫ ICMGeometry.genericFibreProj f := by
  have h := ICMBaseChange.genericFibreBaseChangeIso_hom_fst_proj Bm f
  have h' : ICMGeometry.genericFibreProj (ICMBaseChange.baseChangeStruct Bm f) ≫
      ICMBaseChange.baseChangeProj Bm f =
      (ICMBaseChange.genericFibreBaseChangeIso Bm f).hom ≫
        pullback.fst (ICMGeometry.genericFibreStruct f) Bm.genericMap ≫
          ICMGeometry.genericFibreProj f := by
    rw [h]; rfl
  rw [h', ICMBaseChange.baseChangeGenericIso]
  simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  simp [ICMBaseChange.congrGenericBaseChange]


/-! ### The generic-to-model morphism of a transfer carrier -/

universe u

section Generic

variable {S : ShimuraDatumBoundary.{0}} {Lb : GoodEmbeddingBoundary.{0}}
  {B : ModelGeometryBoundary.{0} S}

/-- The generic-to-model morphism of a transfer carrier, unfolded. -/
theorem targetGenericToBaseChange_hom_eq'
    (D : CorrectedPreabelianTransferData p hp S Lb B) (F : D.TargetGenericFunctoriality) :
    (D.targetGenericToBaseChange F).hom =
      F.hom ≫ (ICMBaseChange.baseChangeGenericIso D.arithmeticBaseMap
          (D.baseGenericIso)
          (D.baseModel_isSmoothIntegralModel).genericIso_over).inv ≫
        ICMGeometry.genericFibreProj D.baseModelOverTargetPrime.structureMorphism := rfl

theorem baseModelOverTargetPrime_structureMorphism
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.baseModelOverTargetPrime.structureMorphism =
      ICMBaseChange.baseChangeStruct D.arithmeticBaseMap D.baseModel.structureMorphism := rfl

theorem baseModelOverTargetPrime_fst
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    pullback.fst D.baseModel.structureMorphism D.arithmeticBaseMap.baseMap =
      ICMBaseChange.baseChangeProj D.arithmeticBaseMap D.baseModel.structureMorphism := rfl

/-- The `𝓜`-coordinate of the generic-to-model morphism of a transfer carrier. -/
theorem targetGenericToBaseChange_hom_fst
    (D : CorrectedPreabelianTransferData p hp S Lb B) (F : D.TargetGenericFunctoriality) :
    (D.targetGenericToBaseChange F).hom ≫
        pullback.fst D.baseModel.structureMorphism D.arithmeticBaseMap.baseMap =
      (F.hom ≫ pullback.fst D.baseGenericShimuraVariety.structureMorphism
          D.genericBaseMap) ≫
        (D.baseGenericIso).inv ≫
          ICMGeometry.genericFibreProj D.baseModel.structureMorphism := by
  have h := baseChangeGenericIso_inv_proj D.arithmeticBaseMap
    (D.baseGenericIso)
    (D.baseModel_isSmoothIntegralModel).genericIso_over
  calc (D.targetGenericToBaseChange F).hom ≫
        pullback.fst D.baseModel.structureMorphism D.arithmeticBaseMap.baseMap
      = F.hom ≫ ((ICMBaseChange.baseChangeGenericIso D.arithmeticBaseMap
            (D.baseGenericIso)
            (D.baseModel_isSmoothIntegralModel).genericIso_over).inv ≫
          ICMGeometry.genericFibreProj (ICMBaseChange.baseChangeStruct
            D.arithmeticBaseMap D.baseModel.structureMorphism) ≫
          ICMBaseChange.baseChangeProj D.arithmeticBaseMap
            D.baseModel.structureMorphism) := rfl
    _ = F.hom ≫ (pullback.fst D.baseGenericShimuraVariety.structureMorphism
          D.arithmeticBaseMap.genericMap ≫
          (D.baseGenericIso).inv ≫
            ICMGeometry.genericFibreProj D.baseModel.structureMorphism) := by rw [h]
    _ = _ := by rw [← Category.assoc]; rfl

end Generic

end StandardModularActualProductionProjection

namespace StandardModularActualProduction

open StandardModularActualProductionProjection

namespace ActualModularProductionInput

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime] {five_le_p : 5 ≤ p}
variable (M : ActualModularProductionInput p hp five_le_p)

local notation "E₀" => StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase M.transferData

/-! ## 2. The toric-target-to-cover comparison and Va3's generic-to-model morphism -/

/-- **The toric-target-to-cover comparison `σ` of the actual production
carrier**: Deligne functoriality from the toric-target index to the Hodge-cover
index, followed by the projection of the functoriality pullback. -/
def sigmaTC (M : ActualModularProductionInput p hp five_le_p) :
    M.transferData.targetGenericShimuraVariety.carrier ⟶
      M.transferData.coverGenericShimuraVariety.carrier :=
  M.transferData.targetToCoverGenericFunctoriality.hom ≫
    pullback.fst M.transferData.coverGenericShimuraVarietyAtCoverPrime.structureMorphism
      M.transferData.targetToCoverFiniteMap.genericBaseMap

theorem sigma_comp_coverFunctoriality (M : ActualModularProductionInput p hp five_le_p) :
    sigmaTC M ≫ ((coverGenericFunctoriality
          (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p).hom ≫
        pullback.fst
          ((actualModularBoundary (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety
            ModularCurveShimura.adjointGroup
            (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
              (ModularPrincipalLevelIndex.three p hp five_le_p))
            (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)).structureMorphism
          (coverToAdjointFiniteMap (p := p) (hp := hp) five_le_p).genericBaseMap) =
      M.transferData.targetGenericFunctoriality.hom ≫
        pullback.fst M.transferData.baseGenericShimuraVariety.structureMorphism
          M.transferData.genericBaseMap := by
  have hT : ((familyAt (exactModularGenericPackage p hp five_le_p)
        (boundary.reflexField (.adjoint)) M.transferData.targetPrime).obj (.target)).carrier =
      ((familyAt (exactModularGenericPackage p hp five_le_p)
        (boundary.reflexField (.adjoint)) (basePrime p hp)).obj (.target)).carrier := by
    rw [StandardModularVa3Arithmetic.targetPrime_eq M.transferData]
    rfl
  have e1 : (coverGenericFunctoriality
        (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p).hom ≫
      pullback.fst
        ((actualModularBoundary (exactModularGenericPackage p hp five_le_p)).genericShimuraVariety
          ModularCurveShimura.adjointGroup
          (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
            (ModularPrincipalLevelIndex.three p hp five_le_p))
          (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)).structureMorphism
        (coverToAdjointFiniteMap (p := p) (hp := hp) five_le_p).genericBaseMap =
      eqToHom rfl ≫ (familyAt (exactModularGenericPackage p hp five_le_p)
        (boundary.reflexField (.adjoint)) (basePrime p hp)).map (.cover) (.adjoint) trivial :=
    familyBaseChangeMap_hom_fst
      (fun u => familyAt (exactModularGenericPackage p hp five_le_p)
        (boundary.reflexField (.adjoint)) u) (.adjoint) (.cover) _ _ _
  have e2 : M.transferData.targetToCoverGenericFunctoriality.hom ≫
      pullback.fst M.transferData.coverGenericShimuraVarietyAtCoverPrime.structureMorphism
        M.transferData.targetToCoverFiniteMap.genericBaseMap =
      eqToHom hT ≫ (familyAt (exactModularGenericPackage p hp five_le_p)
        (boundary.reflexField (.adjoint)) (basePrime p hp)).map (.target) (.cover) trivial :=
    familyBaseChangeMap_hom_fst
      (fun u => familyAt (exactModularGenericPackage p hp five_le_p)
        (boundary.reflexField (.adjoint)) u) (.cover) (.target) _ _ _
  have e3 : M.transferData.targetGenericFunctoriality.hom ≫
      pullback.fst M.transferData.baseGenericShimuraVariety.structureMorphism
        M.transferData.genericBaseMap =
      eqToHom hT ≫ (familyAt (exactModularGenericPackage p hp five_le_p)
        (boundary.reflexField (.adjoint)) (basePrime p hp)).map (.target) (.adjoint) trivial :=
    familyBaseChangeMap_hom_fst
      (fun u => familyAt (exactModularGenericPackage p hp five_le_p)
        (boundary.reflexField (.adjoint)) u) (.adjoint) (.target) _ _ _
  rw [sigmaTC, e2, e1, e3]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  rw [mapComp_familyAt (exactModularGenericPackage p hp five_le_p)
    (boundary.reflexField (.adjoint)) (basePrime p hp) trivial trivial trivial]

theorem sigma_comp_coverToBaseModelHom (M : ActualModularProductionInput p hp five_le_p) :
    sigmaTC M ≫ coverToBaseModelHom
        (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
        M.baseModel M.baseModel_isICM =
      (M.transferData.targetGenericToBaseChange
          M.transferData.targetGenericFunctoriality).hom ≫
        pullback.fst M.transferData.baseModel.structureMorphism
          M.transferData.arithmeticBaseMap.baseMap := by
  rw [targetGenericToBaseChange_hom_fst, ← sigma_comp_coverFunctoriality M,
    coverToBaseModelHom, ← Category.assoc, ← Category.assoc]
  rfl



/-! ## 3. The component machinery of Va3 6.2.3's field `C` is transparent -/

/-- Va3 6.2.3's component comparison at the actual production carrier is the
identity: the Hodge-cover component is *defined* as the transport of the target
component along the base-changed Deligne morphism. -/
theorem comparison_iso_inv :
    M.va3ComponentComparisonC.comparison.iso.inv =
      𝟙 M.va3ComponentComparisonC.targetComponent.carrier := rfl

/-- The Hodge-cover component inclusion is the target-component inclusion
followed by the base change of Deligne's finite Shimura morphism. -/
theorem coverComponent_inclusion :
    M.va3ComponentComparisonC.coverComponent.inclusion =
      M.va3ComponentComparisonC.targetComponent.inclusion ≫
        Va3FiniteGaloisBase.genericComparisonOverExtension (D := M.transferData) E₀ := rfl

/-- Over the trivial reflex-generated Galois base the target component is the
whole target generic Shimura variety, and its inclusion splits the projection of
the pullback along the identity base map. -/
theorem targetComponent_inclusion_fst :
    M.va3ComponentComparisonC.targetComponent.inclusion ≫
        pullback.fst M.transferData.targetGenericShimuraVariety.structureMorphism
          (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
            M.transferData).base.genericMap =
      𝟙 _ := by
  show (𝟙 _ ≫ (selfPullbackIso
      M.transferData.targetGenericShimuraVariety.structureMorphism).hom) ≫ _ = _
  rw [Category.id_comp]
  exact selfPullbackIso_hom_fst _

/-- The base-changed Deligne morphism, read through the canonical cover
comparison, is the projection of the target pullback followed by Deligne
functoriality itself. -/
theorem genericComparisonOverExtension_comp_canonical_inv :
    Va3FiniteGaloisBase.genericComparisonOverExtension (D := M.transferData) E₀ ≫
        (canonicalCoverComparison M.transferData).inv =
      pullback.fst M.transferData.targetGenericShimuraVariety.structureMorphism
          (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
            M.transferData).base.genericMap ≫
        M.transferData.targetToCoverGenericFunctoriality.hom := by
  show pullback.lift _ _ _ ≫ pullback.fst _ _ = _
  exact pullback.lift_fst _ _ _


/-- The defining factorization of `σ`. -/
theorem sigmaTC_def :
    sigmaTC M =
      M.transferData.targetToCoverGenericFunctoriality.hom ≫
        pullback.fst M.transferData.coverGenericShimuraVarietyAtCoverPrime.structureMorphism
          M.transferData.targetToCoverFiniteMap.genericBaseMap := rfl

/-- The cover-prime and base-prime readings of the Hodge-cover generic Shimura
variety, and of the target-to-cover arithmetic base map, agree. -/
theorem fst_bridge :
    pullback.fst M.transferData.coverGenericShimuraVarietyAtCoverPrime.structureMorphism
        M.transferData.targetToCoverFiniteMap.genericBaseMap =
      pullback.fst M.transferData.coverGenericShimuraVariety.structureMorphism
        (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀).genericMap := rfl

/-- The selected integral component is the whole auxiliary source model, so its
projection back to the Hodge-cover model is the arithmetic base-change
projection. -/
theorem sourceProjection_eq :
    M.va3SourceIntegralComponentI.sourceProjection =
      𝟙 (Va3FiniteGaloisBase.sourceModel (D := M.transferData) E₀).carrier ≫
        ICMBaseChange.baseChangeProj (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀)
          M.transferData.coverAllLevel.structureMorphism := rfl

/-- Cancelling the identity component comparison. -/
theorem comparison_iso_inv_comp {Z : Scheme.{0}}
    (g : M.va3ComponentComparisonC.targetComponent.carrier ⟶ Z) :
    M.va3ComponentComparisonC.comparison.iso.inv ≫ g = g := Category.id_comp g

/-- **The generic identification of Va3 6.2.3's integral component, unfolded.**

It is built from `ActualModularProductionInput.coverGenericIso` — the
presentation's own generic identification of the Hodge-cover model — and not
from any chosen integral-canonical-model witness.  This is the step that makes
`va3WiringInputs_hproj` provable. -/
theorem genericIso_hom_eq [IsIso M.va3ComponentComparisonC.coverComponent.inclusion] :
    M.va3SourceIntegralComponentI.genericIso.hom =
      ICMGeometry.genericFibreMap
          (𝟙 (Va3FiniteGaloisBase.sourceModel (D := M.transferData) E₀).carrier) rfl ≫
        ((ICMBaseChange.baseChangeGenericIso
            (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀)
            (StandardModularVa3GenericBoundaryComponent.allLevelIso M.transferData M.coverGenericIso)
            (StandardModularVa3GenericBoundaryComponent.allLevelIso_over M.transferData M.coverGenericIso
            M.coverGenericIso_over)).hom ≫
          (canonicalCoverComparison M.transferData).hom) ≫
        inv M.va3ComponentComparisonC.coverComponent.inclusion := rfl

/-! ## 4. The three steps of the computation -/

/-- **Step 1**: the component machinery cancels, leaving the inverse of Deligne
functoriality from the toric-target index to the Hodge-cover index. -/
@[reassoc]
theorem keyA [IsIso M.transferData.targetToCoverGenericFunctoriality.hom]
    [IsIso M.va3ComponentComparisonC.coverComponent.inclusion] :
    (canonicalCoverComparison M.transferData).hom ≫
        inv M.va3ComponentComparisonC.coverComponent.inclusion ≫
        M.va3ComponentComparisonC.targetComponent.inclusion ≫
        pullback.fst M.transferData.targetGenericShimuraVariety.structureMorphism
          (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
            M.transferData).base.genericMap =
      inv M.transferData.targetToCoverGenericFunctoriality.hom := by
  haveI : IsIso (Va3FiniteGaloisBase.genericComparisonOverExtension
      (D := M.transferData) E₀) :=
    genericComparisonOverExtension_isIso M.transferData inferInstance _
  haveI : IsIso M.va3ComponentComparisonC.targetComponent.inclusion := by
    show IsIso (𝟙 _ ≫ (selfPullbackIso
      M.transferData.targetGenericShimuraVariety.structureMorphism).hom)
    infer_instance
  have hd := genericComparisonOverExtension_comp_canonical_inv M
  have h2 : inv (Va3FiniteGaloisBase.genericComparisonOverExtension (D := M.transferData) E₀) ≫
      pullback.fst M.transferData.targetGenericShimuraVariety.structureMorphism
        (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
          M.transferData).base.genericMap =
      (canonicalCoverComparison M.transferData).inv ≫
        inv M.transferData.targetToCoverGenericFunctoriality.hom := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hd, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hci_inv : inv M.va3ComponentComparisonC.coverComponent.inclusion =
      inv (Va3FiniteGaloisBase.genericComparisonOverExtension (D := M.transferData) E₀) ≫
        inv M.va3ComponentComparisonC.targetComponent.inclusion := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [coverComponent_inclusion M]
    simp
  rw [hci_inv, Category.assoc, IsIso.inv_hom_id_assoc, h2, Iso.hom_inv_id_assoc]

/-- **Step 2**: that inverse, composed with the toric-target generic-to-model
morphism, is the Hodge-cover generic-to-model morphism of [Va3, 6.1.2]. -/
theorem keyB [IsIso M.transferData.targetToCoverGenericFunctoriality.hom] :
    inv M.transferData.targetToCoverGenericFunctoriality.hom ≫
        (M.transferData.targetGenericToBaseChange
          M.transferData.targetGenericFunctoriality).hom ≫
        pullback.fst M.transferData.baseModel.structureMorphism
          M.transferData.arithmeticBaseMap.baseMap =
      pullback.fst M.transferData.coverGenericShimuraVariety.structureMorphism
          (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀).genericMap ≫
        coverToBaseModelHom
          (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
          M.baseModel M.baseModel_isICM := by
  have h := sigma_comp_coverToBaseModelHom M
  rw [sigmaTC_def, fst_bridge] at h
  rw [← h]
  simp only [← Category.assoc]
  rw [IsIso.inv_hom_id, Category.id_comp]

/-- **Step 3**: the Hodge-cover generic-to-model morphism, read through the
scalar extension to Va3's Galois base, is the generic-fibre projection of the
auxiliary source model followed by the base-change projection and the
normalization `ν`.  This is where
`ActualModularProductionInput.coverGenericIso_factorization` — the compatibility
with `CoverModelPresentation.factorization` — enters. -/
theorem keyC :
    (ICMBaseChange.baseChangeGenericIso
          (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀)
          (StandardModularVa3GenericBoundaryComponent.allLevelIso M.transferData M.coverGenericIso)
            (StandardModularVa3GenericBoundaryComponent.allLevelIso_over M.transferData M.coverGenericIso
            M.coverGenericIso_over)).hom ≫
        pullback.fst M.transferData.coverGenericShimuraVariety.structureMorphism
          (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀).genericMap ≫
        coverToBaseModelHom
          (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
          M.baseModel M.baseModel_isICM =
      ICMGeometry.genericFibreProj
          (Va3FiniteGaloisBase.sourceModel (D := M.transferData) E₀).structureMorphism ≫
        ICMBaseChange.baseChangeProj (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀)
          M.transferData.coverAllLevel.structureMorphism ≫
        M.transferData.coverAllLevelToBase := by
  have hinv := baseChangeGenericIso_inv_proj
    (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀)
    (StandardModularVa3GenericBoundaryComponent.allLevelIso M.transferData M.coverGenericIso)
            (StandardModularVa3GenericBoundaryComponent.allLevelIso_over M.transferData M.coverGenericIso
            M.coverGenericIso_over)
  rw [M.coverGenericIso_factorization,
    ← StandardModularVa3GenericBoundaryComponent.allLevelIso_inv_proj]
  calc (ICMBaseChange.baseChangeGenericIso
          (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀)
          (StandardModularVa3GenericBoundaryComponent.allLevelIso M.transferData M.coverGenericIso)
            (StandardModularVa3GenericBoundaryComponent.allLevelIso_over M.transferData M.coverGenericIso
            M.coverGenericIso_over)).hom ≫
        pullback.fst M.transferData.coverGenericShimuraVariety.structureMorphism
          (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀).genericMap ≫
        ((StandardModularVa3GenericBoundaryComponent.allLevelIso M.transferData M.coverGenericIso).inv ≫
          ICMGeometry.genericFibreProj M.transferData.coverAllLevel.structureMorphism ≫
            M.transferData.coverAllLevelToBase)
      = (ICMBaseChange.baseChangeGenericIso
          (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀)
          (StandardModularVa3GenericBoundaryComponent.allLevelIso M.transferData M.coverGenericIso)
            (StandardModularVa3GenericBoundaryComponent.allLevelIso_over M.transferData M.coverGenericIso
            M.coverGenericIso_over)).hom ≫
        (pullback.fst M.transferData.coverGenericShimuraVariety.structureMorphism
            (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀).genericMap ≫
          (StandardModularVa3GenericBoundaryComponent.allLevelIso M.transferData M.coverGenericIso).inv ≫
            ICMGeometry.genericFibreProj M.transferData.coverAllLevel.structureMorphism) ≫
          M.transferData.coverAllLevelToBase := by
        simp only [Category.assoc]
    _ = (ICMBaseChange.baseChangeGenericIso
          (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀)
          (StandardModularVa3GenericBoundaryComponent.allLevelIso M.transferData M.coverGenericIso)
            (StandardModularVa3GenericBoundaryComponent.allLevelIso_over M.transferData M.coverGenericIso
            M.coverGenericIso_over)).hom ≫
        ((ICMBaseChange.baseChangeGenericIso
            (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀)
            (StandardModularVa3GenericBoundaryComponent.allLevelIso M.transferData M.coverGenericIso)
            (StandardModularVa3GenericBoundaryComponent.allLevelIso_over M.transferData M.coverGenericIso
            M.coverGenericIso_over)).inv ≫
          ICMGeometry.genericFibreProj (ICMBaseChange.baseChangeStruct
              (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀)
              M.transferData.coverAllLevel.structureMorphism) ≫
            ICMBaseChange.baseChangeProj
              (Va3FiniteGaloisBase.sourceBase (D := M.transferData) E₀)
              M.transferData.coverAllLevel.structureMorphism) ≫
          M.transferData.coverAllLevelToBase := by rw [hinv]
    _ = _ := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rfl

/-- **Va3 6.2.3's field `K`, remaining equation, proved at the actual modular
production carrier.**

Informal source: Va3, Lemma 6.2.3 through 3.2.14--3.2.15.  On the generic fibre
of the selected integral component `C''_p`, the Hodge-cover normalization
`ν : 𝓜₁ → 𝓜` agrees with the component comparison followed by Deligne's generic
Shimura functoriality morphism into the base model.

This used to be the wiring input `hproj` of `Va3WiringInputs`.  There is now no
caller argument. -/
theorem va3WiringInputs_hproj :
    ICMGeometry.genericFibreProj
          ((StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
              M.transferData).sourceComponentStructure
            M.va3SourceIntegralComponentI.sourceComponent) ≫
        M.va3SourceIntegralComponentI.sourceProjection ≫
          M.transferData.coverAllLevelToBase =
      (M.va3SourceIntegralComponentI.genericIso.hom ≫
          M.va3ComponentComparisonC.comparison.iso.inv ≫
          M.va3ComponentComparisonC.targetComponent.inclusion ≫
          pullback.fst
            M.transferData.targetGenericShimuraVariety.structureMorphism
            (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
              M.transferData).base.genericMap ≫
          (M.transferData.targetGenericToBaseChange
            M.transferData.targetGenericFunctoriality).hom) ≫
        pullback.fst M.transferData.baseModel.structureMorphism
          M.transferData.arithmeticBaseMap.baseMap := by
  haveI : IsIso M.transferData.targetToCoverGenericFunctoriality.hom :=
    StandardModularActualVa3Component.toricToCover_functoriality_hom_isIso
      (exactModularGenericPackage p hp five_le_p) M.transferData.targetToCoverFiniteMap
      (StandardModularVa3Arithmetic.targetPrime_eq M.transferData)
  haveI : IsIso (Va3FiniteGaloisBase.genericComparisonOverExtension
      (D := M.transferData) E₀) :=
    genericComparisonOverExtension_isIso M.transferData inferInstance _
  haveI : IsIso M.va3ComponentComparisonC.targetComponent.inclusion := by
    show IsIso (𝟙 _ ≫ (selfPullbackIso
      M.transferData.targetGenericShimuraVariety.structureMorphism).hom)
    infer_instance
  haveI : IsIso M.va3ComponentComparisonC.coverComponent.inclusion := by
    rw [coverComponent_inclusion M]; infer_instance
  rw [sourceProjection_eq M, Category.id_comp, genericIso_hom_eq M]
  simp only [Category.assoc]
  rw [comparison_iso_inv_comp M, keyA_assoc M, keyB M, keyC M]
  have hmap := ICMGeometry.genericFibreMap_proj
    (fM := (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
      M.transferData).sourceComponentStructure M.va3SourceIntegralComponentI.sourceComponent)
    (fN := (Va3FiniteGaloisBase.sourceModel (D := M.transferData) E₀).structureMorphism)
    (𝟙 (Va3FiniteGaloisBase.sourceModel (D := M.transferData) E₀).carrier) rfl
  have hid : ICMGeometry.genericFibreProj
        ((StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
            M.transferData).sourceComponentStructure
          M.va3SourceIntegralComponentI.sourceComponent) ≫
      𝟙 (Va3FiniteGaloisBase.sourceModel (D := M.transferData) E₀).carrier =
      ICMGeometry.genericFibreProj
        ((StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
            M.transferData).sourceComponentStructure
          M.va3SourceIntegralComponentI.sourceComponent) := Category.comp_id _
  conv_rhs => rw [← Category.assoc, hmap, hid]


end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM
