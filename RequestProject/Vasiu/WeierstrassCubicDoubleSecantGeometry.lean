import RequestProject.Vasiu.WeierstrassCubicDoubleSecantAlgebra
import RequestProject.Vasiu.WeierstrassCubicTripleProduct
import RequestProject.Vasiu.WeierstrassCubicAffineDominance
import RequestProject.Vasiu.WeierstrassCubicProjectiveFlatness
import RequestProject.Vasiu.SchemeProductDominance

/-! # A genuine schematically dominant iterated secant open

The source is the explicit faithful localization of the actual secant/affine
tensor product. Its morphism to the projective triple product is assembled
from the actual Spec/tensor isomorphism and relative product map.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private theorem affineStructure_flat :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.mpr (affineCoordinateRing_flat_over_base W)

instance affinePairOpenInclusion_isSchemeTheoreticallyDominant :
    IsSchemeTheoreticallyDominant (affinePairOpenInclusion W) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))
  letI : Flat f := affineStructure_flat W
  letI : Flat (structureMorphism W) := projectiveScheme_structure_flat W
  let m := pullback.map f f (structureMorphism W) (structureMorphism W)
    (affineChartInclusion W) (affineChartInclusion W) (𝟙 _)
    (by simpa using! (affineChartInclusion_over W).symm)
    (by simpa using! (affineChartInclusion_over W).symm)
  letI : IsSchemeTheoreticallyDominant m :=
    schemeTheoreticallyDominant_pullback_map f f (structureMorphism W) (structureMorphism W)
      (affineChartInclusion W) (affineChartInclusion W) _ _
  have he : affinePairOpenInclusion W =
      (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫ m := rfl
  rw [he]
  infer_instance

instance secantOpenInclusion_isSchemeTheoreticallyDominant :
    IsSchemeTheoreticallyDominant (secantOpenInclusion W) := by
  let i := Spec.map (CommRingCat.ofHom
    (algebraMap (SecantPairRing W) (SecantRing W)))
  letI : IsSchemeTheoreticallyDominant i :=
    schemeTheoreticallyDominant_Spec_map _ (secant_localization_injective W)
  have he : secantOpenInclusion W = i ≫ affinePairOpenInclusion W := rfl
  rw [he]
  infer_instance

instance secantOpenInclusion_quasiCompact : QuasiCompact (secantOpenInclusion W) := by
  letI : Scheme.IsSeparated (projectiveScheme W) := by
    change Scheme.IsSeparated (Proj (degree W))
    infer_instance
  letI : QuasiSeparatedSpace (ProjectiveSquare W) :=
    quasiSeparatedSpace_of_quasiSeparated
      (pullback.fst (structureMorphism W) (structureMorphism W))
  letI : CompactSpace (secantScheme W) :=
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of (SecantRing W))))
  infer_instance

def secantAffineProductInclusion :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap A (SecantRing W))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))) ⟶
        ProjectiveTriple W :=
  pullback.map _ _ (projectiveSquareStructure W) (structureMorphism W)
    (secantOpenInclusion W) (affineChartInclusion W) (𝟙 _) (by
      simpa only [projectiveSquareStructure, secantBaseMap_eq_algebraMap, Category.comp_id]
        using (secantOpenInclusion_over W).symm)
    (by simpa using! (affineChartInclusion_over W).symm)

instance secantAffineProductInclusion_isOpenImmersion :
    IsOpenImmersion (secantAffineProductInclusion W) := by
  dsimp only [secantAffineProductInclusion]
  infer_instance

instance secantAffineProductInclusion_isSchemeTheoreticallyDominant :
    IsSchemeTheoreticallyDominant (secantAffineProductInclusion W) := by
  letI : Flat (structureMorphism W) := projectiveScheme_structure_flat W
  letI : Flat (projectiveSquareStructure W) := by
    dsimp only [projectiveSquareStructure]
    infer_instance
  letI := affineStructure_flat W
  exact schemeTheoreticallyDominant_pullback_map
    (Spec.map (CommRingCat.ofHom (algebraMap A (SecantRing W))))
    (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))))
    (projectiveSquareStructure W) (structureMorphism W)
    (secantOpenInclusion W) (affineChartInclusion W)
    (by simpa only [projectiveSquareStructure, secantBaseMap_eq_algebraMap, Category.comp_id]
      using (secantOpenInclusion_over W).symm)
    (by simpa using! (affineChartInclusion_over W).symm)

abbrev doubleSecantScheme : Scheme.{u} := Spec (CommRingCat.of (DoubleSecantRing W))

/-- The genuine open where `(P,Q)` and `(P+Q,R)` are secants. -/
def doubleSecantTripleInclusion : doubleSecantScheme W ⟶ ProjectiveTriple W :=
  Spec.map (CommRingCat.ofHom (doubleSecantMap W)) ≫
    (pullbackSpecIso A (SecantRing W) (AffineCoordinateRing W)).inv ≫
      secantAffineProductInclusion W

instance doubleSecantTripleInclusion_isOpenImmersion :
    IsOpenImmersion (doubleSecantTripleInclusion W) := by
  dsimp only [doubleSecantTripleInclusion, doubleSecantMap]
  infer_instance

instance doubleSecantTripleInclusion_isSchemeTheoreticallyDominant :
    IsSchemeTheoreticallyDominant (doubleSecantTripleInclusion W) := by
  letI : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (doubleSecantMap W))) :=
    schemeTheoreticallyDominant_Spec_map _ (doubleSecant_localization_injective W)
  dsimp only [doubleSecantTripleInclusion]
  infer_instance

@[reassoc] theorem doubleSecantTripleInclusion_pair12 :
    doubleSecantTripleInclusion W ≫ projectiveTriplePair12 W =
      Spec.map (CommRingCat.ofHom (doubleSecantFirst W)) ≫ secantOpenInclusion W := by
  simp only [doubleSecantTripleInclusion, projectiveTriplePair12,
    secantAffineProductInclusion, pullback.map, Category.assoc,
    pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

@[reassoc] theorem doubleSecantTripleInclusion_third :
    doubleSecantTripleInclusion W ≫ projectiveTripleThird W =
      Spec.map (CommRingCat.ofHom (doubleSecantThird W)) ≫ affineChartInclusion W := by
  simp only [doubleSecantTripleInclusion, projectiveTripleThird,
    secantAffineProductInclusion, pullback.map, Category.assoc,
    pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

@[reassoc] theorem doubleSecantOuter_fst :
    Spec.map (CommRingCat.ofHom (doubleSecantOuter W)) ≫ secantOpenInclusion W ≫
      pullback.fst (structureMorphism W) (structureMorphism W) =
        Spec.map (CommRingCat.ofHom (doubleSecantFirst W)) ≫ secantSum W := by
  rw [secantOpenInclusion_fst, secantSum,
    ← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  exact doubleSecantOuter_left W b

@[reassoc] theorem doubleSecantOuter_snd :
    Spec.map (CommRingCat.ofHom (doubleSecantOuter W)) ≫ secantOpenInclusion W ≫
      pullback.snd (structureMorphism W) (structureMorphism W) =
        Spec.map (CommRingCat.ofHom (doubleSecantThird W)) ≫ affineChartInclusion W := by
  rw [secantOpenInclusion_snd, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  exact doubleSecantOuter_right W b

variable [W.IsElliptic]

@[reassoc] theorem projectiveAddition_secant :
    secantOpenInclusion W ≫ projectiveAddition W = secantSum W := by
  rw [← clearedAdditionAffinePairCover_zero W, Category.assoc,
    projectiveAddition_affine, affinePairSum_secant]

@[reassoc] theorem doubleSecantTripleInclusion_leftPair :
    doubleSecantTripleInclusion W ≫ projectiveTripleLeftPair W =
      Spec.map (CommRingCat.ofHom (doubleSecantOuter W)) ≫ secantOpenInclusion W := by
  apply pullback.hom_ext
  · simp only [Category.assoc, projectiveTripleLeftPair_fst,
      doubleSecantTripleInclusion_pair12_assoc, projectiveAddition_secant,
      secantOpenInclusion_fst, secantSum]
    rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    exact (doubleSecantOuter_left W b).symm
  · simp only [Category.assoc, projectiveTripleLeftPair_snd,
      doubleSecantTripleInclusion_third, secantOpenInclusion_snd]
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    exact (doubleSecantOuter_right W b).symm

@[reassoc] theorem doubleSecantTripleInclusion_leftAssociated :
    doubleSecantTripleInclusion W ≫ projectiveAdditionLeftAssociated W =
      Spec.map (CommRingCat.ofHom (doubleSecantOuter W)) ≫ secantSum W := by
  rw [projectiveAdditionLeftAssociated, ← Category.assoc,
    doubleSecantTripleInclusion_leftPair, Category.assoc, projectiveAddition_secant]

end VasiuICM.WeierstrassCubic
