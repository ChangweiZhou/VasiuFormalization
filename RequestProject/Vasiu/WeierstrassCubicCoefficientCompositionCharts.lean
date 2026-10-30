import RequestProject.Vasiu.WeierstrassCubicCoefficientCompositionRing
import RequestProject.Vasiu.WeierstrassCubicChartCoefficientMaps

/-! Literal Y/Z chart coefficient composition, with explicit equation casts. -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open HomogeneousLocalization WeierstrassCubicYChart
universe u
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

def zChartCurveCast {U V : WeierstrassCurve C} (h : U = V) :
    ZChartRing U ≃+* ZChartRing V :=
  RingEquiv.cast (R := fun W : WeierstrassCurve C => ZChartRing W) h

theorem zChartCurveCast_mk {U V : WeierstrassCurve C} (h : U = V)
    (k : ℕ) (x : CoordinateRing U) (hx : x ∈ degree U (k • 1)) :
    zChartCurveCast h (Away.mk (degree U) (z_mem_degree U) k x hx) =
      Away.mk (degree V) (z_mem_degree V) k (coordinateCurveCast h x)
        (coordinateCurveCast_mem_degree h hx) := by
  cases h
  rfl

theorem zChartCoefficientMap_comp_cast_apply (W : WeierstrassCurve A)
    (f : A →+* B) (g : B →+* C) (x : ZChartRing W) :
    zChartCurveCast (W.map_map f g)
      (zChartCoefficientMap (W.map f) g (zChartCoefficientMap W f x)) =
        zChartCoefficientMap W (g.comp f) x := by
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective (degree W) (z_mem_degree W) x
  simp only [zChartCoefficientMap_mk, zChartCurveCast_mk]
  congr 1
  exact coordinateCoefficientMap_comp_apply W f g a

theorem zChartCoefficientMap_comp (W : WeierstrassCurve A)
    (f : A →+* B) (g : B →+* C) :
    (zChartCoefficientMap (W.map f) g).comp (zChartCoefficientMap W f) =
      (zChartCurveCast (W.map_map f g)).symm.toRingHom.comp
        (zChartCoefficientMap W (g.comp f)) := by
  apply RingHom.ext
  intro x
  apply (zChartCurveCast (W.map_map f g)).injective
  change zChartCurveCast (W.map_map f g)
    (zChartCoefficientMap (W.map f) g (zChartCoefficientMap W f x)) =
    zChartCurveCast (W.map_map f g)
      ((zChartCurveCast (W.map_map f g)).symm
        (zChartCoefficientMap W (g.comp f) x))
  rw [RingEquiv.apply_symm_apply]
  exact zChartCoefficientMap_comp_cast_apply W f g x

def yChartCurveCast {U V : WeierstrassCurve C} (h : U = V) :
    YChartRing U ≃+* YChartRing V :=
  RingEquiv.cast (R := fun W : WeierstrassCurve C => YChartRing W) h

theorem yChartCurveCast_mk {U V : WeierstrassCurve C} (h : U = V)
    (k : ℕ) (x : CoordinateRing U) (hx : x ∈ degree U (k • 1)) :
    yChartCurveCast h (Away.mk (degree U) (y_mem_degree U) k x hx) =
      Away.mk (degree V) (y_mem_degree V) k (coordinateCurveCast h x)
        (coordinateCurveCast_mem_degree h hx) := by
  cases h
  rfl

theorem yChartCoefficientMap_comp_cast_apply (W : WeierstrassCurve A)
    (f : A →+* B) (g : B →+* C) (x : YChartRing W) :
    yChartCurveCast (W.map_map f g)
      (yChartCoefficientMap (W.map f) g (yChartCoefficientMap W f x)) =
        yChartCoefficientMap W (g.comp f) x := by
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective (degree W) (y_mem_degree W) x
  simp only [yChartCoefficientMap_mk, yChartCurveCast_mk]
  congr 1
  exact coordinateCoefficientMap_comp_apply W f g a

theorem yChartCoefficientMap_comp (W : WeierstrassCurve A)
    (f : A →+* B) (g : B →+* C) :
    (yChartCoefficientMap (W.map f) g).comp (yChartCoefficientMap W f) =
      (yChartCurveCast (W.map_map f g)).symm.toRingHom.comp
        (yChartCoefficientMap W (g.comp f)) := by
  apply RingHom.ext
  intro x
  apply (yChartCurveCast (W.map_map f g)).injective
  change yChartCurveCast (W.map_map f g)
    (yChartCoefficientMap (W.map f) g (yChartCoefficientMap W f x)) =
    yChartCurveCast (W.map_map f g)
      ((yChartCurveCast (W.map_map f g)).symm
        (yChartCoefficientMap W (g.comp f) x))
  rw [RingEquiv.apply_symm_apply]
  exact yChartCoefficientMap_comp_cast_apply W f g x

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.zChartCurveCast_mk
#print axioms VasiuICM.WeierstrassCubic.zChartCoefficientMap_comp_cast_apply
#print axioms VasiuICM.WeierstrassCubic.zChartCoefficientMap_comp
#print axioms VasiuICM.WeierstrassCubic.yChartCurveCast_mk
#print axioms VasiuICM.WeierstrassCubic.yChartCoefficientMap_comp_cast_apply
#print axioms VasiuICM.WeierstrassCubic.yChartCoefficientMap_comp
