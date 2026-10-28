import RequestProject.Vasiu.AffineCoefficientRestrictionCartesian
import RequestProject.Vasiu.FilteredCubicClosedImmersionOfCharts

/-! Actual target-open cover descent at ONE fixed coefficient stage.
Every chart map and its range are produced by the same base-change map;
no source-cover substitute or independent local comparison is used. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D : Type u} [CommRing D] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
  (f : X ⟶ Y) (hf : f ≫ q = p)
  (E : Type u) [CommRing E] [Algebra D E]

instance affineCoefficientOpenInclusion_isOpenImmersion (U : Y.Opens) :
    IsOpenImmersion (affineCoefficientBaseChangeMap (U.ι ≫ q) q U.ι rfl E) :=
  MorphismProperty.of_isPullback
    (affineCoefficientBaseChangeMap_isPullback (U.ι ≫ q) q U.ι rfl E).flip inferInstance

theorem affineCoefficientOpenInclusion_opensRange (U : Y.Opens) :
    (affineCoefficientBaseChangeMap (U.ι ≫ q) q U.ι rfl E).opensRange =
      pullback.fst q (Spec.map (CommRingCat.ofHom (algebraMap D E))) ⁻¹ᵁ U := by
  have hh := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (affineCoefficientBaseChangeMap_isPullback (U.ι ≫ q) q U.ι rfl E).flip ⊤
  simpa only [Scheme.Hom.preimage_top,Scheme.Hom.image_top_eq_opensRange,
    Scheme.Opens.opensRange_ι] using hh

theorem affineCoefficientBaseChangeMap_closedImmersion_of_target_cover
    {ι : Type v} (U : ι → Y.Opens) (hcover : (⨆ i, U i) = ⊤)
    (hc : ∀ i, IsClosedImmersion
      (affineCoefficientBaseChangeMap ((f ⁻¹ᵁ U i).ι ≫ p) ((U i).ι ≫ q)
        (f ∣_ U i) (coefficientRestriction_over p q f hf (U i)) E)) :
    IsClosedImmersion (affineCoefficientBaseChangeMap p q f hf E) := by
  let V (i : ι) := pullback ((U i).ι ≫ q)
    (Spec.map (CommRingCat.ofHom (algebraMap D E)))
  let Z (i : ι) := pullback ((f ⁻¹ᵁ U i).ι ≫ p)
    (Spec.map (CommRingCat.ofHom (algebraMap D E)))
  let k (i : ι) : V i ⟶ pullback q (Spec.map (CommRingCat.ofHom (algebraMap D E))) :=
    affineCoefficientBaseChangeMap ((U i).ι ≫ q) q (U i).ι rfl E
  let a (i : ι) : Z i ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap D E))) :=
    affineCoefficientBaseChangeMap ((f ⁻¹ᵁ U i).ι ≫ p) p (f ⁻¹ᵁ U i).ι rfl E
  let γ (i : ι) : Z i ⟶ V i :=
    affineCoefficientBaseChangeMap ((f ⁻¹ᵁ U i).ι ≫ p) ((U i).ι ≫ q)
      (f ∣_ U i) (coefficientRestriction_over p q f hf (U i)) E
  letI (i : ι) : IsOpenImmersion (k i) := affineCoefficientOpenInclusion_isOpenImmersion q E (U i)
  letI (i : ι) : IsClosedImmersion (γ i) := hc i
  apply isClosedImmersion_of_cartesian_open_cover
    (affineCoefficientBaseChangeMap p q f hf E) V Z k a γ
  · intro i
    exact affineCoefficientRestriction_isPullback p q f hf (U i) E
  · change (⨆ i, (affineCoefficientBaseChangeMap ((U i).ι ≫ q) q (U i).ι rfl E).opensRange) = ⊤
    simp_rw [affineCoefficientOpenInclusion_opensRange]
    rw [← Scheme.Hom.preimage_iSup,hcover,Scheme.Hom.preimage_top]

end VasiuICM
#print axioms VasiuICM.affineCoefficientOpenInclusion_isOpenImmersion
#print axioms VasiuICM.affineCoefficientOpenInclusion_opensRange
#print axioms VasiuICM.affineCoefficientBaseChangeMap_closedImmersion_of_target_cover
