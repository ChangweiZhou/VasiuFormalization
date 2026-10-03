import RequestProject.Vasiu.WeierstrassCubicTriplingZeroFibreComponents
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! # The zero fibre is the genuine disjoint union of its two components

The canonical coproduct map from the actual infinity and affine components
is an isomorphism, proved using their open immersions and disjoint cover.
This assertion concerns underlying schemes and does not introduce a group law.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)
variable (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) (h3 : IsUnit (3 : A))

def zeroFibreComponentsMap :
    Spec (CommRingCat.of A) ⨿ Spec (CommRingCat.of (AffineDivisionRing a1 a3)) ⟶
      TriplingZeroFibre a1 a3 hΔ :=
  coprod.desc (zeroInfinityFibreMap a1 a3 hΔ h3) (zeroAffineFibreMap a1 a3 hΔ)

theorem zeroFibreComponentsMap_injective : Function.Injective (zeroFibreComponentsMap a1 a3 hΔ h3) := by
  intro x y h
  obtain ⟨x | x, rfl⟩ := (coprodMk _ _).surjective x
  all_goals obtain ⟨y | y, rfl⟩ := (coprodMk _ _).surjective y
  all_goals simp only [coprodMk_inl, coprodMk_inr,
    ← Scheme.Hom.comp_apply, zeroFibreComponentsMap, coprod.inl_desc, coprod.inr_desc] at h ⊢
  · exact congrArg (coprod.inl : Spec (CommRingCat.of A) ⟶ _) ((zeroInfinityFibreMap a1 a3 hΔ h3).isOpenEmbedding.injective h)
  · exact False.elim ((disjoint_iff.mp (zeroFibre_components_disjoint a1 a3 hΔ h3)).le
      ⟨⟨x, rfl⟩, ⟨y, h.symm⟩⟩)
  · exact False.elim ((disjoint_iff.mp (zeroFibre_components_disjoint a1 a3 hΔ h3)).le
      ⟨⟨y, h.symm⟩, ⟨x, rfl⟩⟩)
  · exact congrArg (coprod.inr : Spec (CommRingCat.of (AffineDivisionRing a1 a3)) ⟶ _)
      ((zeroAffineFibreMap a1 a3 hΔ).isOpenEmbedding.injective h)

instance zeroFibreComponentsMap_isOpenImmersion :
    IsOpenImmersion (zeroFibreComponentsMap a1 a3 hΔ h3) := by
  apply IsOpenImmersion.of_openCover_source _ (coprodOpenCover.{u, 0} _ _)
    (zeroFibreComponentsMap_injective a1 a3 hΔ h3)
  rintro (⟨⟩ | ⟨⟩)
  · change IsOpenImmersion (coprod.inl ≫ coprod.desc _ _)
    rw [coprod.inl_desc]
    infer_instance
  · change IsOpenImmersion (coprod.inr ≫ coprod.desc _ _)
    rw [coprod.inr_desc]
    infer_instance

theorem zeroFibreComponentsMap_surjective : Function.Surjective (zeroFibreComponentsMap a1 a3 hΔ h3) := by
  intro p
  have hp : p ∈ (zeroInfinityFibreMap a1 a3 hΔ h3).opensRange ⊔
      (zeroAffineFibreMap a1 a3 hΔ).opensRange := by
    rw [zeroFibre_components_cover]
    trivial
  rcases hp with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · refine ⟨(coprod.inl : Spec (CommRingCat.of A) ⟶
      Spec (CommRingCat.of A) ⨿ Spec (CommRingCat.of (AffineDivisionRing a1 a3))) q, ?_⟩
    rw [← Scheme.Hom.comp_apply, zeroFibreComponentsMap, coprod.inl_desc]
  · refine ⟨(coprod.inr : Spec (CommRingCat.of (AffineDivisionRing a1 a3)) ⟶
      Spec (CommRingCat.of A) ⨿ Spec (CommRingCat.of (AffineDivisionRing a1 a3))) q, ?_⟩
    rw [← Scheme.Hom.comp_apply, zeroFibreComponentsMap, coprod.inr_desc]

instance zeroFibreComponentsMap_isIso : IsIso (zeroFibreComponentsMap a1 a3 hΔ h3) := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply TopologicalSpace.Opens.ext
  exact Set.range_eq_univ.mpr (zeroFibreComponentsMap_surjective a1 a3 hΔ h3)

/-- The isomorphism uses the two actual component inclusions. -/
def zeroFibreComponentsIso :
    Spec (CommRingCat.of A) ⨿ Spec (CommRingCat.of (AffineDivisionRing a1 a3)) ≅
      TriplingZeroFibre a1 a3 hΔ :=
  asIso (zeroFibreComponentsMap a1 a3 hΔ h3)

/-- The affine component retains the original coefficient map. -/
@[reassoc] theorem zeroAffineFibreMap_over :
    zeroAffineFibreMap a1 a3 hΔ ≫
      pullback.snd (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) =
      Spec.map (CommRingCat.ofHom (algebraMap A (AffineDivisionRing a1 a3))) := by
  rw [← zeroFibre_source_over, zeroAffineFibreMap, Category.assoc,
    zeroFibrePullbackMap_fst_assoc, zeroSourceι_over]
  simp only [zeroAffineFibreIso, Iso.trans_hom, Category.assoc,
    pullback.congrHom_hom, pullback.map, pullback.lift_fst_assoc, Category.id_comp,
    targetZeroProjectivePullbackIso, IsPullback.isoPullback_hom_fst_assoc]
  change Spec.map (CommRingCat.ofHom ((Ideal.quotEquivOfEq (targetZeroIdeal_map_affine a1 a3)).trans
    (zeroAffineQuotientEquiv a1 a3 hΔ)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (targetZeroPullbackQuotient a1 a3 (zeroTargetYPullback a1 a3))) ≫
    Spec.map (CommRingCat.ofHom ((zeroAffineMap a1 a3).comp
      (algebraMap A (AffineCoordinateRing (curve a1 a3))))) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact zeroAffineQuotientEquiv_base a1 a3 hΔ
    (algebraMap A (AffineCoordinateRing (curve a1 a3)) a)

/-- The disjoint-union isomorphism is over the original coefficient base. -/
@[reassoc] theorem zeroFibreComponentsIso_over :
    (zeroFibreComponentsIso a1 a3 hΔ h3).hom ≫
      pullback.snd (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) =
    coprod.desc (𝟙 (Spec (CommRingCat.of A)))
      (Spec.map (CommRingCat.ofHom (algebraMap A (AffineDivisionRing a1 a3)))) := by
  apply coprod.hom_ext
  · simp only [zeroFibreComponentsIso, asIso_hom, zeroFibreComponentsMap,
      coprod.inl_desc_assoc, coprod.inl_desc, zeroInfinityFibreMap_over]
  · simp only [zeroFibreComponentsIso, asIso_hom, zeroFibreComponentsMap,
      coprod.inr_desc_assoc, coprod.inr_desc, zeroAffineFibreMap_over]

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroFibreComponentsIso
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroFibreComponentsIso_over
