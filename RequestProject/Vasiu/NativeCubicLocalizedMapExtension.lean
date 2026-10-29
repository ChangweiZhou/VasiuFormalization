import RequestProject.Vasiu.NativeCubicPuncturedAffineChart
import RequestProject.Vasiu.WeierstrassCubicProjectiveRelativeDimension
import RequestProject.Vasiu.WeierstrassCubicProper

/-! A literal localized affine coefficient map produces its native generic
map and a global over-field extension. Source generic nonvanishing and target
properness are derived. Pointedness is not asserted without a local readback. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] (W V : WeierstrassCurve K)
  (f : AffineCoordinateRing V →ₐ[K] Localization.Away (affineX W))

def nativeLocalizedAffineMap :
    Spec (CommRingCat.of (Localization.Away (affineX W))) ⟶ projectiveScheme V :=
  Spec.map (CommRingCat.ofHom f.toRingHom) ≫ affineChartInclusion V

theorem nativeLocalizedAffineMap_over :
    nativeLocalizedAffineMap W V f ≫ structureMorphism V =
      nativePuncturedAffineChart W ≫ structureMorphism W := by
  have hr : f.toRingHom.comp (algebraMap K (AffineCoordinateRing V)) =
      (algebraMap (AffineCoordinateRing W) (Localization.Away (affineX W))).comp
        (algebraMap K (AffineCoordinateRing W)) := by
    ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      f.commutes, ← IsScalarTower.algebraMap_apply]
  simp only [nativeLocalizedAffineMap, nativePuncturedAffineChart, Category.assoc,
    affineChartInclusion_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun z => Spec.map (CommRingCat.ofHom z)) hr

def nativeLocalizedAffineGenericMap :
    letI := projectiveScheme_isIntegral W
    Spec (projectiveScheme W).functionField ⟶ projectiveScheme V := by
  letI := projectiveScheme_isIntegral W
  letI := nativePuncturedAffineChart_nonempty W
  exact RationalExtension.genericPointLiftToNonemptyOpen (nativePuncturedAffineChart W) ≫
    nativeLocalizedAffineMap W V f

theorem nativeLocalizedAffineGenericMap_over :
    letI := projectiveScheme_isIntegral W
    nativeLocalizedAffineGenericMap W V f ≫ structureMorphism V =
      (projectiveScheme W).fromSpecStalk (_root_.genericPoint (projectiveScheme W)) ≫
        structureMorphism W := by
  letI := projectiveScheme_isIntegral W
  letI := nativePuncturedAffineChart_nonempty W
  dsimp only [nativeLocalizedAffineGenericMap]
  rw [Category.assoc, nativeLocalizedAffineMap_over, ← Category.assoc,
    RationalExtension.genericPointLiftToNonemptyOpen_fac]

theorem exists_nativeCubicExtension_of_localizedAffineMap [W.IsElliptic] [V.IsElliptic] :
    letI := projectiveScheme_isIntegral W
    ∃ g : projectiveScheme W ⟶ projectiveScheme V,
      g ≫ structureMorphism V = structureMorphism W ∧
      (projectiveScheme W).fromSpecStalk (_root_.genericPoint (projectiveScheme W)) ≫ g =
        nativeLocalizedAffineGenericMap W V f := by
  letI := projectiveScheme_isIntegral W
  letI : SmoothOfRelativeDimension 1 (structureMorphism W) :=
    projectiveScheme_structure_smoothOfRelativeDimension W
  letI : IsProper (structureMorphism V) := structureMorphism_isProper V
  exact RationalExtension.exists_global_over_base_of_smoothCurve_to_proper K
    (structureMorphism W) (structureMorphism V) (nativeLocalizedAffineGenericMap W V f)
    (nativeLocalizedAffineGenericMap_over W V f)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeLocalizedAffineMap_over
#print axioms VasiuICM.WeierstrassCubic.nativeLocalizedAffineGenericMap_over
#print axioms VasiuICM.WeierstrassCubic.exists_nativeCubicExtension_of_localizedAffineMap
