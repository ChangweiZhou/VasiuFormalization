import RequestProject.Vasiu.WeierstrassCubicSecantCoefficientMap
import RequestProject.Vasiu.WeierstrassCubicDoubleSecantGeometry

/-! # The actual projective coefficient morphism preserves addition

The actual secant formula is natural on the schematically dominant secant
open. Separatedness then proves equality on the entire relative square.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) (f : A →+* B)

/-- The induced coefficient morphism on the actual relative projective square. -/
def projectiveSquareCoefficientMap : ProjectiveSquare (W.map f) ⟶ ProjectiveSquare W :=
  pullback.map _ _ _ _ (projectiveCoefficientMap W f) (projectiveCoefficientMap W f)
    (Spec.map (CommRingCat.ofHom f))
    (projectiveCoefficientMap_over W f).symm (projectiveCoefficientMap_over W f).symm

@[reassoc] theorem projectiveSquareCoefficientMap_fst :
    projectiveSquareCoefficientMap W f ≫
      pullback.fst (structureMorphism W) (structureMorphism W) =
    pullback.fst (structureMorphism (W.map f)) (structureMorphism (W.map f)) ≫
      projectiveCoefficientMap W f := by
  simp only [projectiveSquareCoefficientMap, pullback.map, pullback.lift_fst]

@[reassoc] theorem projectiveSquareCoefficientMap_snd :
    projectiveSquareCoefficientMap W f ≫
      pullback.snd (structureMorphism W) (structureMorphism W) =
    pullback.snd (structureMorphism (W.map f)) (structureMorphism (W.map f)) ≫
      projectiveCoefficientMap W f := by
  simp only [projectiveSquareCoefficientMap, pullback.map, pullback.lift_snd]

@[reassoc] private theorem secantCoefficientMap_left_spec :
    Spec.map (CommRingCat.ofHom (secantLeft (W.map f))) ≫
      Spec.map (CommRingCat.ofHom (affineCoefficientMap W f)) =
    Spec.map (CommRingCat.ofHom (secantCoefficientMap W f)) ≫
      Spec.map (CommRingCat.ofHom (secantLeft W)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (RingHom.ext (secantCoefficientMap_left W f)).symm

@[reassoc] private theorem secantCoefficientMap_right_spec :
    Spec.map (CommRingCat.ofHom (secantRight (W.map f))) ≫
      Spec.map (CommRingCat.ofHom (affineCoefficientMap W f)) =
    Spec.map (CommRingCat.ofHom (secantCoefficientMap W f)) ≫
      Spec.map (CommRingCat.ofHom (secantRight W)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (RingHom.ext (secantCoefficientMap_right W f)).symm

@[reassoc] theorem secantOpenInclusion_projectiveSquareCoefficientMap :
    secantOpenInclusion (W.map f) ≫ projectiveSquareCoefficientMap W f =
      Spec.map (CommRingCat.ofHom (secantCoefficientMap W f)) ≫ secantOpenInclusion W := by
  apply pullback.hom_ext
  · simp only [Category.assoc, projectiveSquareCoefficientMap_fst,
      secantOpenInclusion_fst_assoc, secantOpenInclusion_fst,
      affineChartInclusion_projectiveCoefficientMap, secantCoefficientMap_left_spec_assoc]
  · simp only [Category.assoc, projectiveSquareCoefficientMap_snd,
      secantOpenInclusion_snd_assoc, secantOpenInclusion_snd,
      affineChartInclusion_projectiveCoefficientMap, secantCoefficientMap_right_spec_assoc]

variable [W.IsElliptic]

/-- The actual coefficient morphism is compatible with the actual projective addition. -/
@[reassoc] theorem projectiveAddition_coefficient :
    projectiveAddition (W.map f) ≫ projectiveCoefficientMap W f =
      projectiveSquareCoefficientMap W f ≫ projectiveAddition W := by
  letI : IsSeparated (structureMorphism W) := by
    dsimp only [structureMorphism]
    infer_instance
  have hover :
      (projectiveAddition (W.map f) ≫ projectiveCoefficientMap W f) ≫ structureMorphism W =
        (projectiveSquareCoefficientMap W f ≫ projectiveAddition W) ≫ structureMorphism W := by
    simp only [Category.assoc, projectiveCoefficientMap_over,
      projectiveAddition_over_assoc, projectiveAddition_over,
      projectiveSquareCoefficientMap_fst_assoc]
  apply schemeMorphisms_eq_of_schemeTheoreticallyDominant (structureMorphism W)
    hover (secantOpenInclusion (W.map f))
  rw [← Category.assoc, projectiveAddition_secant,
    secantSum_projectiveCoefficientMap,
    ← Category.assoc, secantOpenInclusion_projectiveSquareCoefficientMap,
    Category.assoc, projectiveAddition_secant]

end VasiuICM.WeierstrassCubic
