import RequestProject.Va3.PrimeToPLevelLink
import RequestProject.Va3.ShimuraGenericTower

/-!
# (T3) The generic fibre of the full model is the prime-to-`p` tower ([De2, 2.7, 5.4])

For the full model `C` of `(G₂, X₂)` over `O = O_(v₁)` (base-changed from `O_(v₂)`, Va3 6.2.3), (T3)
identifies the generic fibre of each level `M/K` with `Sh_{H_{2,p} × K}(G₂, X₂)` base-changed along
`Frac O_(v₁) ← Frac O_(v₂)`, over `Frac O_(v₁)`. With it, the open and closed immersion of Va3 3.2.15
at a prime-to-`p` level gives the open immersion `g : Sh_{K₁}(G₁) → (M/K₂)_E` that
`ShimuraGenericData.ofTowerOpen` uses.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteLevel ICMGeometry

variable {S : ShimuraDatumBoundary.{0}} {B : ShimuraTowerBoundary S}
  {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : S.Datum}
  {v₁ : ReflexPrimeDatum (S.reflexField X₁)} {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
  {Γ₁ Γ₂ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  [Group Γ₂] [TopologicalSpace Γ₂] [IsTopologicalGroup Γ₂]
  {T : HealthyRegularTestClass v₁.localRing}

/-- The base change `Spec Frac O_(v₁) → Spec Frac O_(v₂)`. -/
abbrev reflexBaseMap (hle : (S.reflexField X₂).field ≤ (S.reflexField X₁).field)
    (hlo : v₂.LiesOver hle v₁) :
    genericBase v₁.localRing ⟶ genericBase v₂.localRing :=
  Spec.map (CommRingCat.ofHom (ReflexPrimeDatum.fractionRingHom hlo))

/-- **(T3)** The generic fibres of the levels of the full model `C` of `(G₂,X₂)` over `O_(v₁)` are the
base changes of the boundary's `Sh_{H_{2,p} × K}(G₂,X₂)` ([De2, 2.7, 5.4]; Va3 3.2.3 1), 6.2.3). -/
structure GenericFibreLink (C : FullPrimeToPSourceConclusion Γ₂ T)
    (P₂ : PrimeToPShimuraTower B G₂ X₂ v₂ Γ₂)
    (hle : (S.reflexField X₂).field ≤ (S.reflexField X₁).field) (hlo : v₂.LiesOver hle v₁) where
  iso : ∀ K : CompactOpenSubgroup Γ₂, genericFibre (C.levels K).structMor ≅
    pullback (B.genericShimuraVariety G₂ (P₂.level K) X₂ _ v₂).structureMorphism
      (reflexBaseMap hle hlo)
  iso_over : ∀ K, (iso K).hom ≫ pullback.snd _ _ = genericFibreStruct (C.levels K).structMor

namespace GenericFibreLink

variable {C : FullPrimeToPSourceConclusion Γ₂ T} {P₂ : PrimeToPShimuraTower B G₂ X₂ v₂ Γ₂}

/-- **The map `Sh_{K₁}(G₁) → (M/K₂)_E`** through 3.2.14 and (T3). -/
def levelMap (P₁ : PrimeToPShimuraTower B G₁ X₁ v₁ Γ₁) {H₂ : FiniteAdelicLevel G₂}
    (K₁ : CompactOpenSubgroup Γ₁) (K₂ : CompactOpenSubgroup Γ₂)
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ (P₁.level K₁) H₂ v₁ v₂)
    (L3 : GenericFibreLink C P₂ f.targetReflexField_le_source f.sourcePrime_liesOver_target)
    (hK : (P₁.level K₁).MapsTo (P₂.level K₂) f.tripleMap.pairMap.hom) :
    (P₁.levels K₁).Q ⟶ genericFibre (C.levels K₂).structMor :=
  (P₁.levelIso K₁).hom ≫ remark3214Hom B.toModelGeometryBoundary f (P₂.level K₂) hK ≫
    (L3.iso K₂).inv

theorem isOpenImmersion_levelMap (P₁ : PrimeToPShimuraTower B G₁ X₁ v₁ Γ₁)
    {H₂ : FiniteAdelicLevel G₂} (K₁ : CompactOpenSubgroup Γ₁) (K₂ : CompactOpenSubgroup Γ₂)
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ (P₁.level K₁) H₂ v₁ v₂)
    (L3 : GenericFibreLink C P₂ f.targetReflexField_le_source f.sourcePrime_liesOver_target)
    (hK : (P₁.level K₁).MapsTo (P₂.level K₂) f.tripleMap.pairMap.hom)
    [IsOpenImmersion (remark3214Hom B.toModelGeometryBoundary f (P₂.level K₂) hK)] :
    IsOpenImmersion (levelMap P₁ K₁ K₂ f L3 hK) := by
  unfold levelMap
  have h1 : IsOpenImmersion (P₁.levelIso K₁).hom := inferInstance
  have h3 : IsOpenImmersion (L3.iso K₂).inv := by
    have : IsIso (L3.iso K₂).inv := inferInstance
    exact IsOpenImmersion.of_isIso _
  have h23 : IsOpenImmersion (remark3214Hom B.toModelGeometryBoundary f (P₂.level K₂) hK ≫
      (L3.iso K₂).inv) := @IsOpenImmersion.comp _ _ _ _ _ inferInstance h3
  exact @IsOpenImmersion.comp _ _ _ _ _ h1 h23

end GenericFibreLink

end VasiuICM.Va3
