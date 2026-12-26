import RequestProject.Va3.FullModelBaseChange
import RequestProject.Va3.GenericFibreLink

/-!
# (T3) for a base-changed full model

If the generic fibres of the levels of a full model `C₂` of `(G₂,X₂)` over `O_(v₂)` are the boundary's
`Sh_{P₂.level K}(G₂,X₂)` (the identification of an integral canonical model, Va3 3.2.3 1)), then for a flat
cartesian `B' : O_(v₂) → O_(v₁)` inducing the reflex field inclusion on fraction fields, the base change
of `C₂` to `O_(v₁)` satisfies (T3) (`genericFibreLink_baseChange`). With `FullModelBaseChange.baseChange`
this removes (T3) and the model over `O_(v₁)` from the inputs of 6.2.3 direction 1 (OPEN-10).
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteLevel ICMGeometry ICMBaseChange
  VasiuICM.Va3.FullModelBaseChange

variable {S : ShimuraDatumBoundary.{0}} {B : ShimuraTowerBoundary S}
  {G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : S.Datum}
  {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
  [IsDomain v₂.localRing] [IsDiscreteValuationRing v₂.localRing]
  {Γ₂ : Type} [Group Γ₂] [TopologicalSpace Γ₂] [IsTopologicalGroup Γ₂] [TotallyDisconnectedSpace Γ₂]
  {T₂ : HealthyRegularTestClass v₂.localRing} {T : HealthyRegularTestClass v₁.localRing}
  (C₂ : FullPrimeToPSourceConclusion Γ₂ T₂)
  (hfin : ∀ ⦃H H' : CompactOpenSubgroup Γ₂⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
    IsFinite (C₂.levels.transition h))
  (B' : ArithmeticBaseMap v₂.localRing v₁.localRing) (hflat : Flat B'.baseMap) (hB : IsCartesian B')
  (hR : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme v₁.localRing), T.IsHealthyRegular fY →
    T₂.IsHealthyRegular (fY ≫ B'.baseMap))
  (P₂ : PrimeToPShimuraTower B G₂ X₂ v₂ Γ₂)
  (e : ∀ K : CompactOpenSubgroup Γ₂, genericFibre (C₂.levels K).structMor ≅
    (B.genericShimuraVariety G₂ (P₂.level K) X₂ _ v₂).carrier)
  (he : ∀ K, (e K).hom ≫ (B.genericShimuraVariety G₂ (P₂.level K) X₂ _ v₂).structureMorphism =
    genericFibreStruct (C₂.levels K).structMor)
  (hle : (S.reflexField X₂).field ≤ (S.reflexField X₁).field) (hlo : v₂.LiesOver hle v₁)
  (hgen : B'.genericMap = reflexBaseMap hle hlo)

omit [IsDomain v₂.localRing] [IsDiscreteValuationRing v₂.localRing] [IsTopologicalGroup Γ₂]
  [TotallyDisconnectedSpace Γ₂] in
private theorem eqToHom_gFS {O : Type} [CommRing O] {X : Scheme.{0}}
    {g g' : X ⟶ baseScheme O} (h : g = g') :
    eqToHom (congrArg genericFibre h) ≫ genericFibreStruct g' = genericFibreStruct g := by
  subst h; simp

/-- **(T3) for the base change of `C₂` to `O_(v₁)`.** -/
def genericFibreLink_baseChange :
    GenericFibreLink (FullModelBaseChange.baseChange C₂ hfin B' hflat hB hR) P₂ hle hlo where
  iso K := eqToIso (congrArg genericFibre (bcLevels_structMor C₂ hfin B' hflat K)) ≪≫
    genericFibreBaseChangeIso B' (C₂.levels K).structMor ≪≫ congrGenericBaseChange B' (e K) (he K) ≪≫
    pullback.congrHom rfl hgen
  iso_over K := by
    have h1 : (pullback.congrHom (rfl : (B.genericShimuraVariety G₂ (P₂.level K) X₂ _ v₂).structureMorphism = _)
        hgen).hom ≫ pullback.snd _ (reflexBaseMap hle hlo) = pullback.snd _ B'.genericMap := by
      simp [pullback.congrHom_hom]
    have h2 : (congrGenericBaseChange B' (e K) (he K)).hom ≫ pullback.snd _ B'.genericMap =
        pullback.snd _ _ := by simp
    have h3 := genericFibreBaseChangeIso_hom_snd B' (C₂.levels K).structMor
    have h4 := eqToHom_gFS (bcLevels_structMor C₂ hfin B' hflat K)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans h2))).trans h3))).trans h4)

end VasiuICM.Va3
