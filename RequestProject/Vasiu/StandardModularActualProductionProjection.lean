import RequestProject.Vasiu.StandardModularActualProduction

/-! Actual finite-production projection readbacks. The generic algebraic projection and
composition lemmas are retained unchanged; the endpoint consumes the corrected
live input and its finite generic identification. Historical component-wiring
lemmas requiring old ICM/full-to-finite generic identifications are not exported.
Their exact source is preserved as verification text, not asserted here. -/
noncomputable section
namespace VasiuICM
open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericPackage StandardModularActualGenericBoundary

namespace StandardModularActualProductionProjection

variable {p : ℕ} {hp : p.Prime}

/-! ## 1. Algebraic comparison-map readbacks

The packageFamily/familyAt lemmas in this section concern the retained legacy
algebraic package when specialized to that package. They do not certify its
sigma-quotient branch as canonical Shimura functoriality. The final live
production endpoint below is generic in the current transferData boundary and
does not apply these legacy package specializations. -/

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

namespace StandardModularActualProduction.ActualModularProductionInput
variable {p : ℕ} {hp : p.Prime} {five_le_p : 5 ≤ p}
variable (M : ActualModularProductionInput p hp five_le_p)

/-- The actual finite target-to-base-change projection uses exactly the
finite generic identification in the corrected transfer data. -/
theorem targetGenericToBaseChange_hom_fst
    (F : M.transferData.TargetGenericFunctoriality) :
    (M.transferData.targetGenericToBaseChange F).hom ≫
        pullback.fst M.transferData.baseModel.structureMorphism
          M.transferData.arithmeticBaseMap.baseMap =
      (F.hom ≫ pullback.fst M.transferData.baseGenericShimuraVariety.structureMorphism
          M.transferData.genericBaseMap) ≫
        M.transferData.baseGenericIso.inv ≫
          ICMGeometry.genericFibreProj M.transferData.baseModel.structureMorphism :=
  StandardModularActualProductionProjection.targetGenericToBaseChange_hom_fst
    M.transferData F

end StandardModularActualProduction.ActualModularProductionInput
end VasiuICM

#print axioms VasiuICM.StandardModularActualProductionProjection.familyBaseChangeMap_hom_fst
#print axioms VasiuICM.StandardModularActualProductionProjection.mapComp_familyAt
#print axioms VasiuICM.StandardModularActualProductionProjection.targetGenericToBaseChange_hom_fst
#print axioms VasiuICM.StandardModularActualProduction.ActualModularProductionInput.targetGenericToBaseChange_hom_fst
