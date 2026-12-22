import RequestProject.Vasiu.WeierstrassCubicCoefficientOpenPreimages
import RequestProject.Vasiu.WeierstrassCubicChartCoefficientPushout
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Projective coefficient base change

The actual projective coefficient morphism is cartesian over the original
coefficient map. The proof uses the proved Y/Z cover, its actual inverse-image
equalities, and the coefficient pushouts on the two degree-zero chart rings.
No cartesian square, preimage equality, or universal-property witness is an
assumption of the global theorem.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
open WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private def baseChangeChartElem : Fin 2 → CoordinateRing W := ![y W, z W]

private theorem baseChangeChart_mem (i : Fin 2) :
    baseChangeChartElem W i ∈ degree W 1 := by
  fin_cases i
  · exact y_mem_degree W
  · exact z_mem_degree W

private def baseChangeChartι (i : Fin 2) :
    Spec (CommRingCat.of (Away (degree W) (baseChangeChartElem W i))) ⟶
      projectiveScheme W :=
  Proj.awayι (degree W) (baseChangeChartElem W i) (baseChangeChart_mem W i) (by decide)

private instance baseChangeChartι_isOpenImmersion (i : Fin 2) :
    IsOpenImmersion (baseChangeChartι W i) := by
  unfold baseChangeChartι
  infer_instance

private def baseChangeCover : (projectiveScheme W).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 2)
    (fun i => Spec (CommRingCat.of (Away (degree W) (baseChangeChartElem W i))))
    (baseChangeChartι W) (by
      intro p
      have hp : p ∈ (baseChangeChartι W 0).opensRange ⊔
          (baseChangeChartι W 1).opensRange := by
        simp only [baseChangeChartι, Proj.opensRange_awayι]
        change p ∈ Proj.basicOpen (degree W) (y W) ⊔ Proj.basicOpen (degree W) (z W)
        rw [y_z_basicOpen_cover]
        trivial
      rcases hp with hp | hp
      · exact ⟨0, hp⟩
      · exact ⟨1, hp⟩) (fun _ => inferInstance)

private theorem yAwayι_over :
    Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) ≫
        structureMorphism W =
      Spec.map (CommRingCat.ofHom (yChartBaseMap W)) := by
  unfold structureMorphism
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

private theorem zAwayι_over :
    Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) ≫
        structureMorphism W =
      Spec.map (CommRingCat.ofHom (zChartBaseMap W)) := by
  unfold structureMorphism
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

-- A concrete chart pullback identifies its source with the categorical
-- preimage used by `Scheme.isPullback_of_openCover`.
private theorem isPullback_on_preimage
    {X' X U' U S' S : Scheme.{u}}
    (g : U' ⟶ U) (i' : U' ⟶ X') (i : U ⟶ X) (f : X' ⟶ X)
    (π' : X' ⟶ S') (π : X ⟶ S) (base : S' ⟶ S)
    (hchart : IsPullback g i' i f)
    (haff : IsPullback g (i' ≫ π') (i ≫ π) base) :
    IsPullback (pullback.snd f i) (pullback.fst f i ≫ π') (i ≫ π) base := by
  refine haff.of_iso hchart.flip.isoPullback (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.comp_id] using!
      hchart.flip.isoPullback_hom_snd.symm
  · simpa only [Iso.refl_hom, Category.comp_id, Category.assoc] using!
      (congrArg (fun k => k ≫ π') hchart.flip.isoPullback_hom_fst).symm
  · simp
  · simp

variable {B : Type u} [CommRing B] (f : A →+* B)

private theorem yCoefficient_chart_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (yChartCoefficientMap W f)))
      (Proj.awayι (degree (W.map f)) (y (W.map f)) (y_mem_degree (W.map f)) (by decide))
      (Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide))
      (projectiveCoefficientMap W f) := by
  apply IsOpenImmersion.isPullback
  · exact yAwayι_projectiveCoefficientMap W f
  · simpa only [Proj.opensRange_awayι] using! projectiveCoefficientMap_preimage_y W f

private theorem zCoefficient_chart_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (zChartCoefficientMap W f)))
      (Proj.awayι (degree (W.map f)) (z (W.map f)) (z_mem_degree (W.map f)) (by decide))
      (Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide))
      (projectiveCoefficientMap W f) := by
  apply IsOpenImmersion.isPullback
  · exact zAwayι_projectiveCoefficientMap W f
  · simpa only [Proj.opensRange_awayι] using! projectiveCoefficientMap_preimage_z W f

/-- Arbitrary coefficient change of the actual projective cubic is the
categorical pullback over the original coefficient rings. -/
theorem projectiveCoefficient_isPullback :
    IsPullback (projectiveCoefficientMap W f) (structureMorphism (W.map f))
      (structureMorphism W) (Spec.map (CommRingCat.ofHom f)) := by
  apply Scheme.isPullback_of_openCover (projectiveCoefficientMap W f)
    (structureMorphism (W.map f)) (structureMorphism W)
    (Spec.map (CommRingCat.ofHom f)) (baseChangeCover W)
  intro i
  change Fin 2 at i
  fin_cases i
  · change IsPullback
      (pullback.snd (projectiveCoefficientMap W f)
        (Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide)))
      (pullback.fst (projectiveCoefficientMap W f)
        (Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide)) ≫
          structureMorphism (W.map f))
      (Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) ≫ structureMorphism W)
      (Spec.map (CommRingCat.ofHom f))
    apply isPullback_on_preimage _ _ _ _ _ _ _ (yCoefficient_chart_isPullback W f)
    rw [yAwayι_over, yAwayι_over]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (yChartCoefficient_isPushout W f)).flip
  · change IsPullback
      (pullback.snd (projectiveCoefficientMap W f)
        (Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide)))
      (pullback.fst (projectiveCoefficientMap W f)
        (Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide)) ≫
          structureMorphism (W.map f))
      (Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) ≫ structureMorphism W)
      (Spec.map (CommRingCat.ofHom f))
    apply isPullback_on_preimage _ _ _ _ _ _ _ (zCoefficient_chart_isPullback W f)
    rw [zAwayι_over, zAwayι_over]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (zChartCoefficient_isPushout W f)).flip

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.projectiveCoefficient_isPullback
