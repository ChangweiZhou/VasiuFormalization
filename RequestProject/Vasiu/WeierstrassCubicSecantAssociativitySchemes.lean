import RequestProject.Vasiu.WeierstrassCubicSecantAssociativityMaps
import RequestProject.Vasiu.WeierstrassCubicGlobalAddition

/-! # Comparison of actual iterated secant scheme maps

The source is arbitrary. On its actual affine open cover the compatibility
equalities give equal ring maps, and the arbitrary-ring secant identity applies.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private theorem secant_affine_comp_injective {R : CommRingCat.{u}}
    (f g : CommRingCat.of (SecantRing W) ⟶ R)
    (p q : AffineCoordinateRing W →+* SecantRing W)
    (h : Spec.map f ≫ Spec.map (CommRingCat.ofHom p) ≫ affineChartInclusion W =
      Spec.map g ≫ Spec.map (CommRingCat.ofHom q) ≫ affineChartInclusion W) :
    f.hom.comp p = g.hom.comp q := by
  have he : Spec.map f ≫ Spec.map (CommRingCat.ofHom p) =
      Spec.map g ≫ Spec.map (CommRingCat.ofHom q) := by
    apply (cancel_mono (affineChartInclusion W)).mp
    simpa only [Category.assoc] using! h
  simp only [← Spec.map_comp] at he
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)

/-- Two actual iterated secant diagrams with the same three inputs have equal outputs. -/
theorem secantSchemeMaps_associativity {T : Scheme.{u}}
    (f₁₂ f₂₃ fL fR : T ⟶ secantScheme W)
    (h₂ : f₁₂ ≫ secantOpenInclusion W ≫
        pullback.snd (structureMorphism W) (structureMorphism W) =
      f₂₃ ≫ secantOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W))
    (hL₁ : fL ≫ secantOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) = f₁₂ ≫ secantSum W)
    (hL₂ : fL ≫ secantOpenInclusion W ≫
        pullback.snd (structureMorphism W) (structureMorphism W) =
      f₂₃ ≫ secantOpenInclusion W ≫
        pullback.snd (structureMorphism W) (structureMorphism W))
    (hR₁ : fR ≫ secantOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) = f₂₃ ≫ secantSum W)
    (hR₂ : fR ≫ secantOpenInclusion W ≫
        pullback.snd (structureMorphism W) (structureMorphism W) =
      f₁₂ ≫ secantOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W)) :
    fL ≫ secantSum W = fR ≫ secantSum W := by
  apply T.affineOpenCover.openCover.hom_ext
  intro k
  let r₁₂ := Spec.preimage (T.affineOpenCover.f k ≫ f₁₂)
  let r₂₃ := Spec.preimage (T.affineOpenCover.f k ≫ f₂₃)
  let rL := Spec.preimage (T.affineOpenCover.f k ≫ fL)
  let rR := Spec.preimage (T.affineOpenCover.f k ≫ fR)
  have hm (a b : T ⟶ secantScheme W) (p q : AffineCoordinateRing W →+* SecantRing W)
      (h : a ≫ Spec.map (CommRingCat.ofHom p) ≫ affineChartInclusion W =
        b ≫ Spec.map (CommRingCat.ofHom q) ≫ affineChartInclusion W) :
      (Spec.preimage (T.affineOpenCover.f k ≫ a)).hom.comp p =
        (Spec.preimage (T.affineOpenCover.f k ≫ b)).hom.comp q := by
    apply secant_affine_comp_injective W
    simp only [Spec.map_preimage, Category.assoc]
    exact congrArg (fun z => T.affineOpenCover.f k ≫ z) h
  have he : rL.hom.comp (secantSumRingHom W) = rR.hom.comp (secantSumRingHom W) := by
    apply secantRingMaps_associativity W r₁₂.hom r₂₃.hom rL.hom rR.hom
    · exact hm _ _ _ _ (by
        simpa only [secantOpenInclusion_fst, secantOpenInclusion_snd, Category.assoc] using! h₂)
    · exact hm _ _ _ _ (by
        simpa only [secantOpenInclusion_fst, secantSum, Category.assoc] using! hL₁)
    · exact hm _ _ _ _ (by
        simpa only [secantOpenInclusion_snd, Category.assoc] using! hL₂)
    · exact hm _ _ _ _ (by
        simpa only [secantOpenInclusion_fst, secantSum, Category.assoc] using! hR₁)
    · exact hm _ _ _ _ (by
        simpa only [secantOpenInclusion_fst, secantOpenInclusion_snd, Category.assoc] using! hR₂)
  have hs : Spec.map rL ≫ secantSum W = Spec.map rR ≫ secantSum W := by
    simp only [secantSum, ← Category.assoc, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext he
  simpa only [rL, rR, Spec.map_preimage, Category.assoc] using! hs

end VasiuICM.WeierstrassCubic
