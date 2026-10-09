import RequestProject.Vasiu.WeierstrassCubicIntrinsicTriplingSecant
import RequestProject.Vasiu.WeierstrassCubicIntrinsicTorsion

/-! # The actual group multiplication on the tangent-then-secant source -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A]

@[reassoc] theorem projectiveAddition_tangent (W : WeierstrassCurve A) [W.IsElliptic] :
    tangentNeighborhoodOpenInclusion W ≫ projectiveAddition W = tangentNeighborhoodSum W := by
  rw [← clearedAdditionAffinePairCover_one W, Category.assoc,
    projectiveAddition_affine, affinePairSum_tangent]

variable (a1 a3 : A)
local notation "W₃" => (WeierstrassCurve.mk a1 0 a3 0 0)

@[reassoc] theorem triplingTangent_fst :
    Spec.map (CommRingCat.ofHom (triplingTangentPullback a1 a3)) ≫
      tangentNeighborhoodOpenInclusion W₃ ≫
        pullback.fst (structureMorphism W₃) (structureMorphism W₃) =
      triplingComparisonInclusion a1 a3 := by
  rw [tangentNeighborhoodOpenInclusion_fst, ← Category.assoc, ← Spec.map_comp]
  unfold triplingComparisonInclusion
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext (triplingTangentPullback_left a1 a3))

@[reassoc] theorem triplingTangent_snd :
    Spec.map (CommRingCat.ofHom (triplingTangentPullback a1 a3)) ≫
      tangentNeighborhoodOpenInclusion W₃ ≫
        pullback.snd (structureMorphism W₃) (structureMorphism W₃) =
      triplingComparisonInclusion a1 a3 := by
  rw [tangentNeighborhoodOpenInclusion_snd, ← Category.assoc, ← Spec.map_comp]
  unfold triplingComparisonInclusion
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext (triplingTangentPullback_right a1 a3))

@[reassoc] theorem triplingComparisonInclusion_double
    [hE : (WeierstrassCurve.mk a1 0 a3 0 0 : WeierstrassCurve A).IsElliptic] :
    triplingComparisonInclusion a1 a3 ≫ projectiveMultiplicationBy W₃ 2 =
      Spec.map (CommRingCat.ofHom (triplingDoublePullback a1 a3)) ≫ affineChartInclusion W₃ := by
  change triplingComparisonInclusion a1 a3 ≫ (projectiveCommGroupScheme W₃).mulByN (1 + 1) = _
  rw [CommGroupSchemeOver.mulByN_add]
  simp only [CommGroupSchemeOver.mulByN_one]
  change triplingComparisonInclusion a1 a3 ≫
    (pullback.lift (𝟙 (projectiveScheme W₃)) (𝟙 (projectiveScheme W₃)) _ ≫
      projectiveAddition W₃) = _
  rw [← Category.assoc]
  have h : triplingComparisonInclusion a1 a3 ≫
      pullback.lift (𝟙 (projectiveScheme W₃)) (𝟙 (projectiveScheme W₃))
        (by simp) =
    Spec.map (CommRingCat.ofHom (triplingTangentPullback a1 a3)) ≫
      tangentNeighborhoodOpenInclusion W₃ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, triplingTangent_fst]
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, triplingTangent_snd]
  rw [h, Category.assoc, projectiveAddition_tangent, tangentNeighborhoodSum,
    ← Category.assoc, ← Spec.map_comp]
  rfl

@[reassoc] theorem triplingSecant_fst :
    Spec.map (CommRingCat.ofHom (triplingSecantPullback a1 a3)) ≫ secantOpenInclusion W₃ ≫
      pullback.fst (structureMorphism W₃) (structureMorphism W₃) =
    Spec.map (CommRingCat.ofHom (triplingDoublePullback a1 a3)) ≫ affineChartInclusion W₃ := by
  rw [secantOpenInclusion_fst, ← Category.assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext (triplingSecantPullback_left a1 a3))

@[reassoc] theorem triplingSecant_snd :
    Spec.map (CommRingCat.ofHom (triplingSecantPullback a1 a3)) ≫ secantOpenInclusion W₃ ≫
      pullback.snd (structureMorphism W₃) (structureMorphism W₃) =
      triplingComparisonInclusion a1 a3 := by
  rw [secantOpenInclusion_snd, ← Category.assoc, ← Spec.map_comp]
  unfold triplingComparisonInclusion
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext (triplingSecantPullback_right a1 a3))

@[reassoc] theorem triplingComparisonInclusion_multiplicationByThree
    [hE : (WeierstrassCurve.mk a1 0 a3 0 0 : WeierstrassCurve A).IsElliptic] :
    triplingComparisonInclusion a1 a3 ≫ projectiveMultiplicationBy W₃ 3 =
      Spec.map (CommRingCat.ofHom (intrinsicTriplingAffinePullback a1 a3)) ≫ affineChartInclusion W₃ := by
  change triplingComparisonInclusion a1 a3 ≫ (projectiveCommGroupScheme W₃).mulByN (2 + 1) = _
  rw [CommGroupSchemeOver.mulByN_add]
  simp only [CommGroupSchemeOver.mulByN_one]
  change triplingComparisonInclusion a1 a3 ≫
    (pullback.lift (projectiveMultiplicationBy W₃ 2) (𝟙 (projectiveScheme W₃)) _ ≫
      projectiveAddition W₃) = _
  rw [← Category.assoc]
  have hc : projectiveMultiplicationBy W₃ 2 ≫ structureMorphism W₃ =
      (𝟙 (projectiveScheme W₃)) ≫ structureMorphism W₃ := by
    rw [Category.id_comp]
    exact CommGroupSchemeOver.mulByN_comp_hom (projectiveCommGroupScheme W₃) 2
  have h : triplingComparisonInclusion a1 a3 ≫
      pullback.lift (projectiveMultiplicationBy W₃ 2) (𝟙 (projectiveScheme W₃)) hc =
    Spec.map (CommRingCat.ofHom (triplingSecantPullback a1 a3)) ≫ secantOpenInclusion W₃ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, triplingSecant_fst,
        triplingComparisonInclusion_double]
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, triplingSecant_snd]
  rw [h, Category.assoc, projectiveAddition_secant, secantSum,
    ← Category.assoc, ← Spec.map_comp]
  rfl

end VasiuICM.WeierstrassCubic
