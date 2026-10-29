import RequestProject.Vasiu.DeuringThreeSourceThreeOpenCover
import RequestProject.Vasiu.DeuringThreeGenericOriginAgreement
import RequestProject.Vasiu.GenericExtensionOpenReadback
import RequestProject.Vasiu.WeierstrassCubicOriginGeometry

/-! The genuine kernel of the constructed morphism is covered by the two
actual H-neighborhoods. The x-invertible branch is proved empty using its
actual affine-target formula, not by point-counting or a rank assumption. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic RationalExtension
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
local instance : Scheme.IsSeparated (projectiveScheme (targetCurve a b)) := by
  change Scheme.IsSeparated (Proj (degree (targetCurve a b)))
  infer_instance
local instance : Nontrivial (LocalizedSource a b) :=
  nativeAffineXLocalization_nontrivial (sourceCurve a b)

variable (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
  (hgeneric : (projectiveScheme (sourceCurve a b)).fromSpecStalk
      (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
    nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
      (canonicalLocalizedAffineMap a b))

include hgeneric in
theorem globalExtension_punctured_readback :
    nativePuncturedAffineChart (sourceCurve a b) ≫ g =
      nativeLocalizedAffineMap (sourceCurve a b) (targetCurve a b)
        (canonicalLocalizedAffineMap a b) :=
  global_extension_open_readback (nativePuncturedAffineChart (sourceCurve a b))
    g (nativeLocalizedAffineMap (sourceCurve a b) (targetCurve a b)
      (canonicalLocalizedAffineMap a b)) hgeneric

abbrev GlobalKernel := pullback g (yOriginSection (targetCurve a b))

include hgeneric in
theorem globalKernel_punctured_preimage_eq_bot :
    pullback.fst g (yOriginSection (targetCurve a b)) ⁻¹ᵁ
      (nativePuncturedAffineChart (sourceCurve a b)).opensRange = ⊥ := by
  apply le_antisymm _ bot_le
  intro p hp
  obtain ⟨q, hq⟩ := Scheme.Hom.mem_opensRange.mp hp
  have hpb := congrArg (fun f : GlobalKernel a b g ⟶ projectiveScheme (targetCurve a b) => f p)
    (pullback.condition (f := g) (g := yOriginSection (targetCurve a b)))
  have hl := congrArg (fun f : Spec (CommRingCat.of (LocalizedSource a b)) ⟶
      projectiveScheme (targetCurve a b) => f q)
    (globalExtension_punctured_readback a b g hgeneric)
  have he : yOriginSection (targetCurve a b)
      (pullback.snd g (yOriginSection (targetCurve a b)) p) =
      affineChartInclusion (targetCurve a b)
        (Spec.map (CommRingCat.ofHom (localizedAffineRingHom a b)) q) := by
    calc
      _ = g (pullback.fst g (yOriginSection (targetCurve a b)) p) := hpb.symm
      _ = g (nativePuncturedAffineChart (sourceCurve a b) q) := congrArg g hq.symm
      _ = nativeLocalizedAffineMap (sourceCurve a b) (targetCurve a b)
          (canonicalLocalizedAffineMap a b) q := hl
      _ = _ := rfl
  have hm : pullback.snd g (yOriginSection (targetCurve a b)) p ∈
      yOriginSection (targetCurve a b) ⁻¹ᵁ (affineChartInclusion (targetCurve a b)).opensRange := by
    change yOriginSection (targetCurve a b)
      (pullback.snd g (yOriginSection (targetCurve a b)) p) ∈
        (affineChartInclusion (targetCurve a b)).opensRange
    rw [he]
    exact Scheme.Hom.mem_opensRange.mpr ⟨_, rfl⟩
  rw [yOriginSection_preimage_affine_eq_bot] at hm
  exact hm

include hgeneric in
theorem globalKernel_twoOpenCover :
    (pullback.fst g (yOriginSection (targetCurve a b)) ⁻¹ᵁ
      (originNeighborhoodInclusion a b).opensRange) ⊔
    (pullback.fst g (yOriginSection (targetCurve a b)) ⁻¹ᵁ
      (inverseOriginNeighborhoodInclusion a b).opensRange) = ⊤ := by
  have h := congrArg
    (fun U => pullback.fst g (yOriginSection (targetCurve a b)) ⁻¹ᵁ U)
    (sourceThreeOpenCover a b (source_elliptic_units a b).1)
  simpa only [Scheme.Hom.preimage_sup, Scheme.Hom.preimage_top,
    globalKernel_punctured_preimage_eq_bot a b g hgeneric, bot_sup_eq] using h

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.globalExtension_punctured_readback
#print axioms VasiuICM.DeuringThreeCandidate.globalKernel_punctured_preimage_eq_bot
#print axioms VasiuICM.DeuringThreeCandidate.globalKernel_twoOpenCover
