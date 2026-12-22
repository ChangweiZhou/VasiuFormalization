import RequestProject.Vasiu.WeierstrassCubicGlobalAdditionCommutativity
import RequestProject.Vasiu.WeierstrassCubicProjectiveNegationOrigin

/-! # Inverse inputs on the genuine four-chart affine addition cover -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def inverseOriginNormalizedChart {R : Type u} [CommRing R] (b : A →+* R) :
    NormalizedCubicChart W b ![0,1,0] where
  isY := true
  hom := b.comp (yOriginRingHom W)
  inverse := 1
  inverse_spec := by simp [normalizedChartPivot]
  base_spec a := by
    change b (yOriginRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) = b a
    rw [yOriginRingHom_base]
  coord_spec i := by
    fin_cases i
    · change b (yOriginRingHom W (affineU W)) = 0*1
      rw [yOriginRingHom_U, map_zero, zero_mul]
    · change b (yOriginRingHom W 1) = 1*1
      rw [map_one, map_one, one_mul]
    · change b (yOriginRingHom W (affineV W)) = 0*1
      rw [yOriginRingHom_V, map_zero, zero_mul]

theorem inverseOriginNormalizedChart_toScheme {R : Type u} [CommRing R] (b : A →+* R) :
    (inverseOriginNormalizedChart W b).toScheme =
      Spec.map (CommRingCat.ofHom b) ≫ yOriginSection W := by
  simp only [inverseOriginNormalizedChart, NormalizedCubicChart.toScheme,
    normalizedChartInclusion, yOriginSection, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem affineInverse_denominator {R : Type u} [CommRing R]
    (f : SecantPairRing W →+* R)
    (hn : f.comp (tangentPairRight W) =
      (f.comp (tangentPairLeft W)).comp (affineNegationRingHom W)) (b : Bool) :
    f (affineAdditionDenominator W b) = 0 := by
  have hx : f (tangentPairRight W (affineX W)) = f (tangentPairLeft W (affineX W)) := by
    simpa only [RingHom.comp_apply, affineNegationRingHom_X] using!
      RingHom.congr_fun hn (affineX W)
  have hy : f (tangentPairRight W (affineY W)) =
      -f (tangentPairLeft W (affineY W))-
        f (algebraMap A (SecantPairRing W) W.a₁)*f (tangentPairLeft W (affineX W))-
          f (algebraMap A (SecantPairRing W) W.a₃) := by
    simpa only [RingHom.comp_apply, affineNegationRingHom_Y, map_sub, map_neg,
      map_mul, tangentPairLeft_base] using RingHom.congr_fun hn (affineY W)
  cases b
  · change f (tangentPairLeft W (affineX W)-tangentPairRight W (affineX W)) = 0
    rw [map_sub, hx, sub_self]
  · change f (tangentPairLeft W (affineY W)+tangentPairRight W (affineY W)+
      algebraMap A (SecantPairRing W) W.a₁*tangentPairRight W (affineX W)+
        algebraMap A (SecantPairRing W) W.a₃) = 0
    rw [map_add, map_add, map_add, map_mul, hx, hy]
    ring

theorem additionChart_inverse_compare {R : Type u} [CommRing R]
    (i : Fin 4) (f : AdditionChartRing W i →+* R)
    (hn : (f.comp (additionChartPairMap W i)).comp (tangentPairRight W) =
      ((f.comp (additionChartPairMap W i)).comp (tangentPairLeft W)).comp
        (affineNegationRingHom W)) :
    Spec.map (CommRingCat.ofHom f) ≫ additionChartSum W i =
      Spec.map (CommRingCat.ofHom
        ((f.comp (additionChartPairMap W i)).comp (algebraMap A (SecantPairRing W)))) ≫
          yOriginSection W := by
  let g := f.comp (additionChartPairMap W i)
  have hd : g (affineAdditionDenominator W (additionChartTangent i)) = 0 :=
    affineInverse_denominator W g hn _
  have hx : g (affineAdditionTriple W (additionChartTangent i) 0) = 0 := by
    rw [affineAdditionTriple_map, hd]
    simp [clearedAdditionPolynomialTriple]
  have hz : g (affineAdditionTriple W (additionChartTangent i) 2) = 0 := by
    rw [affineAdditionTriple_map, hd]
    simp [clearedAdditionPolynomialTriple]
  rw [additionChartSum, ← NormalizedCubicChart.map_toScheme,
    ← inverseOriginNormalizedChart_toScheme]
  apply NormalizedCubicChart.compare
  · rfl
  · intro j k
    change g (affineAdditionTriple W (additionChartTangent i) j)*(![0,1,0] k) =
      g (affineAdditionTriple W (additionChartTangent i) k)*(![0,1,0] j)
    fin_cases j <;> fin_cases k <;> simp [hx, hz]

theorem additionChart_scheme_inverse_compare {T : Scheme.{u}} (i : Fin 4)
    (l : T ⟶ Spec (CommRingCat.of (AdditionChartRing W i)))
    (hn : l ≫ additionChartInclusion W i ≫ Spec.map (CommRingCat.ofHom (tangentPairRight W)) =
      l ≫ additionChartInclusion W i ≫ Spec.map (CommRingCat.ofHom (tangentPairLeft W)) ≫
        affineNegation W) :
    l ≫ additionChartSum W i = l ≫ additionChartInclusion W i ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (SecantPairRing W))) ≫ yOriginSection W := by
  apply T.affineOpenCover.openCover.hom_ext
  intro k
  let f := Spec.preimage (T.affineOpenCover.f k ≫ l)
  have hf : Spec.map f = T.affineOpenCover.f k ≫ l := Spec.map_preimage _
  have hm : (f.hom.comp (additionChartPairMap W i)).comp (tangentPairRight W) =
      ((f.hom.comp (additionChartPairMap W i)).comp (tangentPairLeft W)).comp
        (affineNegationRingHom W) := by
    have he := congrArg (fun t => T.affineOpenCover.f k ≫ t) hn
    have he' : Spec.map f ≫ additionChartInclusion W i ≫
        Spec.map (CommRingCat.ofHom (tangentPairRight W)) =
      Spec.map f ≫ additionChartInclusion W i ≫
        Spec.map (CommRingCat.ofHom (tangentPairLeft W)) ≫ affineNegation W := by
      simpa only [hf, Category.assoc] using! he
    simp only [additionChartInclusion, affineNegation, ← Spec.map_comp] at he'
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he')
  have hs := additionChart_inverse_compare W i f.hom hm
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] at hs
  change Spec.map f ≫ additionChartSum W i = Spec.map f ≫ additionChartInclusion W i ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (SecantPairRing W))) ≫ yOriginSection W at hs
  simpa only [hf, Category.assoc] using! hs

variable [W.IsElliptic]

theorem affinePairSum_inverse {T : Scheme.{u}}
    (l : T ⟶ Spec (CommRingCat.of (SecantPairRing W)))
    (hn : l ≫ Spec.map (CommRingCat.ofHom (tangentPairRight W)) =
      l ≫ Spec.map (CommRingCat.ofHom (tangentPairLeft W)) ≫ affineNegation W) :
    l ≫ affinePairSum W =
      l ≫ Spec.map (CommRingCat.ofHom (algebraMap A (SecantPairRing W))) ≫ yOriginSection W := by
  let C := (clearedAdditionAffinePairCover W).openCover
  apply Scheme.Cover.hom_ext (C.pullback₁ l)
  intro i
  change Fin 4 at i
  let v := (C.pullback₁ l).f i
  let k := C.pullbackHom l i
  have hk : k ≫ additionChartInclusion W i = v ≫ l := C.pullbackHom_map l i
  have hn' : k ≫ additionChartInclusion W i ≫ Spec.map (CommRingCat.ofHom (tangentPairRight W)) =
      k ≫ additionChartInclusion W i ≫ Spec.map (CommRingCat.ofHom (tangentPairLeft W)) ≫
        affineNegation W := by
    simp only [← Category.assoc, hk]
    simpa only [Category.assoc] using! congrArg (fun t => v ≫ t) hn
  have hs := additionChart_scheme_inverse_compare W i k hn'
  change v ≫ (l ≫ affinePairSum W) = _
  calc
    _ = k ≫ additionChartSum W i := by
      rw [← Category.assoc, ← hk, Category.assoc, additionChartInclusion_eq_cover,
        additionChartSum_eq_restriction]
    _ = _ := by rw [hs, ← Category.assoc k, hk, Category.assoc]

end VasiuICM.WeierstrassCubic
