import RequestProject.Vasiu.WeierstrassCubicCoefficientCastCover

/-! Opaque per-chart projective composition identities. Each proof uses only
named coefficient/cast equations and generic Spec composition. -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
universe u
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
variable (W : WeierstrassCurve A) (f : A →+* B) (g : B →+* C)

theorem yAwayι_projectiveCoefficientMap_comp :
    Proj.awayι (degree ((W.map f).map g)) (y ((W.map f).map g)) (y_mem_degree ((W.map f).map g)) (by decide) ≫
      (projectiveCoefficientMap (W.map f) g ≫ projectiveCoefficientMap W f) =
    Proj.awayι (degree ((W.map f).map g)) (y ((W.map f).map g)) (y_mem_degree ((W.map f).map g)) (by decide) ≫
      (eqToHom (congrArg projectiveScheme (W.map_map f g)) ≫
        projectiveCoefficientMap W (g.comp f)) := by
  calc
    _ = Spec.map (CommRingCat.ofHom (yChartCoefficientMap (W.map f) (g))) ≫ (Proj.awayι (degree (W.map f)) (y (W.map f)) (y_mem_degree (W.map f)) (by decide) ≫ projectiveCoefficientMap W f) :=
      yAwayι_projectiveCoefficientMap_assoc (W.map f) g _
    _ = Spec.map (CommRingCat.ofHom (yChartCoefficientMap (W.map f) (g))) ≫ (Spec.map (CommRingCat.ofHom (yChartCoefficientMap (W) (f))) ≫ Proj.awayι (degree (W)) (y (W)) (y_mem_degree (W)) (by decide)) :=
      congrArg (fun k => Spec.map (CommRingCat.ofHom (yChartCoefficientMap (W.map f) (g))) ≫ k) (yAwayι_projectiveCoefficientMap W f)
    _ = Spec.map (CommRingCat.ofHom ((yChartCoefficientMap (W.map f) (g)).comp (yChartCoefficientMap (W) (f)))) ≫ Proj.awayι (degree (W)) (y (W)) (y_mem_degree (W)) (by decide) :=
      coefficientSpec_comp_post (yChartCoefficientMap (W) (f)) (yChartCoefficientMap (W.map f) (g)) _
    _ = Spec.map (CommRingCat.ofHom (((yChartCurveCast (W.map_map f g)).symm.toRingHom).comp (yChartCoefficientMap (W) (g.comp f)))) ≫ Proj.awayι (degree (W)) (y (W)) (y_mem_degree (W)) (by decide) :=
      congrArg (fun k => Spec.map (CommRingCat.ofHom k) ≫ Proj.awayι (degree (W)) (y (W)) (y_mem_degree (W)) (by decide))
        (yChartCoefficientMap_comp W f g)
    _ = Spec.map (CommRingCat.ofHom ((yChartCurveCast (W.map_map f g)).symm.toRingHom)) ≫ (Spec.map (CommRingCat.ofHom (yChartCoefficientMap (W) (g.comp f))) ≫ Proj.awayι (degree (W)) (y (W)) (y_mem_degree (W)) (by decide)) :=
      (coefficientSpec_comp_post (yChartCoefficientMap (W) (g.comp f)) ((yChartCurveCast (W.map_map f g)).symm.toRingHom) _).symm
    _ = Spec.map (CommRingCat.ofHom ((yChartCurveCast (W.map_map f g)).symm.toRingHom)) ≫ (Proj.awayι (degree (W.map (g.comp f))) (y (W.map (g.comp f))) (y_mem_degree (W.map (g.comp f))) (by decide) ≫ projectiveCoefficientMap W (g.comp f)) :=
      congrArg (fun k => Spec.map (CommRingCat.ofHom ((yChartCurveCast (W.map_map f g)).symm.toRingHom)) ≫ k)
        (yAwayι_projectiveCoefficientMap W (g.comp f)).symm
    _ = _ := (yAwayι_curveCast_assoc (W.map_map f g) _).symm

theorem zAwayι_projectiveCoefficientMap_comp :
    Proj.awayι (degree ((W.map f).map g)) (z ((W.map f).map g)) (z_mem_degree ((W.map f).map g)) (by decide) ≫
      (projectiveCoefficientMap (W.map f) g ≫ projectiveCoefficientMap W f) =
    Proj.awayι (degree ((W.map f).map g)) (z ((W.map f).map g)) (z_mem_degree ((W.map f).map g)) (by decide) ≫
      (eqToHom (congrArg projectiveScheme (W.map_map f g)) ≫
        projectiveCoefficientMap W (g.comp f)) := by
  calc
    _ = Spec.map (CommRingCat.ofHom (zChartCoefficientMap (W.map f) (g))) ≫ (Proj.awayι (degree (W.map f)) (z (W.map f)) (z_mem_degree (W.map f)) (by decide) ≫ projectiveCoefficientMap W f) :=
      zAwayι_projectiveCoefficientMap_assoc (W.map f) g _
    _ = Spec.map (CommRingCat.ofHom (zChartCoefficientMap (W.map f) (g))) ≫ (Spec.map (CommRingCat.ofHom (zChartCoefficientMap (W) (f))) ≫ Proj.awayι (degree (W)) (z (W)) (z_mem_degree (W)) (by decide)) :=
      congrArg (fun k => Spec.map (CommRingCat.ofHom (zChartCoefficientMap (W.map f) (g))) ≫ k) (zAwayι_projectiveCoefficientMap W f)
    _ = Spec.map (CommRingCat.ofHom ((zChartCoefficientMap (W.map f) (g)).comp (zChartCoefficientMap (W) (f)))) ≫ Proj.awayι (degree (W)) (z (W)) (z_mem_degree (W)) (by decide) :=
      coefficientSpec_comp_post (zChartCoefficientMap (W) (f)) (zChartCoefficientMap (W.map f) (g)) _
    _ = Spec.map (CommRingCat.ofHom (((zChartCurveCast (W.map_map f g)).symm.toRingHom).comp (zChartCoefficientMap (W) (g.comp f)))) ≫ Proj.awayι (degree (W)) (z (W)) (z_mem_degree (W)) (by decide) :=
      congrArg (fun k => Spec.map (CommRingCat.ofHom k) ≫ Proj.awayι (degree (W)) (z (W)) (z_mem_degree (W)) (by decide))
        (zChartCoefficientMap_comp W f g)
    _ = Spec.map (CommRingCat.ofHom ((zChartCurveCast (W.map_map f g)).symm.toRingHom)) ≫ (Spec.map (CommRingCat.ofHom (zChartCoefficientMap (W) (g.comp f))) ≫ Proj.awayι (degree (W)) (z (W)) (z_mem_degree (W)) (by decide)) :=
      (coefficientSpec_comp_post (zChartCoefficientMap (W) (g.comp f)) ((zChartCurveCast (W.map_map f g)).symm.toRingHom) _).symm
    _ = Spec.map (CommRingCat.ofHom ((zChartCurveCast (W.map_map f g)).symm.toRingHom)) ≫ (Proj.awayι (degree (W.map (g.comp f))) (z (W.map (g.comp f))) (z_mem_degree (W.map (g.comp f))) (by decide) ≫ projectiveCoefficientMap W (g.comp f)) :=
      congrArg (fun k => Spec.map (CommRingCat.ofHom ((zChartCurveCast (W.map_map f g)).symm.toRingHom)) ≫ k)
        (zAwayι_projectiveCoefficientMap W (g.comp f)).symm
    _ = _ := (zAwayι_curveCast_assoc (W.map_map f g) _).symm

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.yAwayι_projectiveCoefficientMap_comp
#print axioms VasiuICM.WeierstrassCubic.zAwayι_projectiveCoefficientMap_comp
