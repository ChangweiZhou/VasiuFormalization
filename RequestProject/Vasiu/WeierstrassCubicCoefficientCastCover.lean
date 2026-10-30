import RequestProject.Vasiu.WeierstrassCubicCoefficientCompositionCharts
import RequestProject.Vasiu.WeierstrassCubicProjectiveCoefficientMap

/-! Actual projective coefficient composition with the explicit equation
transport from `map_map`. No strict equality of the source schemes is assumed. -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization WeierstrassCubicYChart
universe u
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

@[reassoc] theorem yAwayι_curveCast {U V : WeierstrassCurve C} (h : U = V) :
    Proj.awayι (degree U) (y U) (y_mem_degree U) (by decide) ≫
      eqToHom (congrArg projectiveScheme h) =
    Spec.map (CommRingCat.ofHom (yChartCurveCast h).symm.toRingHom) ≫
      Proj.awayι (degree V) (y V) (y_mem_degree V) (by decide) := by
  cases h
  change _ ≫ 𝟙 _ = Spec.map (𝟙 _) ≫ _
  rw [Spec.map_id]
  simp only [Category.comp_id, Category.id_comp]

@[reassoc] theorem zAwayι_curveCast {U V : WeierstrassCurve C} (h : U = V) :
    Proj.awayι (degree U) (z U) (z_mem_degree U) (by decide) ≫
      eqToHom (congrArg projectiveScheme h) =
    Spec.map (CommRingCat.ofHom (zChartCurveCast h).symm.toRingHom) ≫
      Proj.awayι (degree V) (z V) (z_mem_degree V) (by decide) := by
  cases h
  change _ ≫ 𝟙 _ = Spec.map (𝟙 _) ≫ _
  rw [Spec.map_id]
  simp only [Category.comp_id, Category.id_comp]

private def compositionChartElement (W : WeierstrassCurve C) : Fin 2 → CoordinateRing W :=
  ![y W, z W]
private theorem compositionChartElement_mem (W : WeierstrassCurve C) (i : Fin 2) :
    compositionChartElement W i ∈ degree W 1 := by
  fin_cases i
  · exact y_mem_degree W
  · exact z_mem_degree W
private def compositionChartInclusion (W : WeierstrassCurve C) (i : Fin 2) :
    Spec (CommRingCat.of (Away (degree W) (compositionChartElement W i))) ⟶
      projectiveScheme W :=
  Proj.awayι (degree W) (compositionChartElement W i)
    (compositionChartElement_mem W i) (by decide)
private instance (W : WeierstrassCurve C) (i : Fin 2) :
    IsOpenImmersion (compositionChartInclusion W i) := by
  unfold compositionChartInclusion
  infer_instance
private def compositionChartCover (W : WeierstrassCurve C) :
    (projectiveScheme W).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 2)
    (fun i => Spec (CommRingCat.of (Away (degree W) (compositionChartElement W i))))
    (compositionChartInclusion W) (by
      intro p
      have hp : p ∈ (compositionChartInclusion W 0).opensRange ⊔
          (compositionChartInclusion W 1).opensRange := by
        simp only [compositionChartInclusion, Proj.opensRange_awayι]
        change p ∈ Proj.basicOpen (degree W) (y W) ⊔ Proj.basicOpen (degree W) (z W)
        rw [y_z_basicOpen_cover]
        trivial
      rcases hp with hp | hp
      · exact ⟨0, hp⟩
      · exact ⟨1, hp⟩) (fun _ => inferInstance)

theorem projective_hom_ext_y_z (W : WeierstrassCurve C) {T : Scheme.{u}}
    (a b : projectiveScheme W ⟶ T)
    (hy : Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) ≫ a =
      Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) ≫ b)
    (hz : Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) ≫ a =
      Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) ≫ b) : a = b := by
  apply (compositionChartCover W).hom_ext
  intro i
  change Fin 2 at i
  fin_cases i
  · exact hy
  · exact hz

theorem coefficientSpec_comp_post {D : Type u} [CommRing D]
    (f : A →+* B) (g : B →+* D) {T : Scheme.{u}}
    (k : Spec (CommRingCat.of A) ⟶ T) :
    Spec.map (CommRingCat.ofHom g) ≫ (Spec.map (CommRingCat.ofHom f) ≫ k) =
      Spec.map (CommRingCat.ofHom (g.comp f)) ≫ k := by
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.yAwayι_curveCast
#print axioms VasiuICM.WeierstrassCubic.zAwayι_curveCast
#print axioms VasiuICM.WeierstrassCubic.projective_hom_ext_y_z
#print axioms VasiuICM.WeierstrassCubic.coefficientSpec_comp_post
