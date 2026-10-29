import RequestProject.Vasiu.DeuringThreePositiveKernelSection
import RequestProject.Vasiu.WeierstrassCubicOriginGeometry

/-! Pairwise disjointness of the three literal kernel sections. In particular
their pairwise scheme pullbacks are empty, not merely unequal rational maps. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]

private theorem origin_disjoint_affine_section (W : WeierstrassCurve K)
    (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (AffineCoordinateRing W))) :
    Disjoint (Set.range (yOriginSection W)) (Set.range (f ≫ affineChartInclusion W)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have hm : x ∈ yOriginSection W ⁻¹ᵁ (affineChartInclusion W).opensRange := by
    change yOriginSection W x ∈ (affineChartInclusion W).opensRange
    rw [← hy]
    exact Scheme.Hom.mem_opensRange.mpr ⟨f y, rfl⟩
  rw [yOriginSection_preimage_affine_eq_bot] at hm
  exact hm

theorem origin_negativeKernelSection_disjoint :
    Disjoint (Set.range (yOriginSection (sourceCurve a b)))
      (Set.range (negativeKernelSection a b)) :=
  origin_disjoint_affine_section (sourceCurve a b)
    (Spec.map (CommRingCat.ofHom (negativeKernelAffineMap a b).toRingHom))

theorem origin_positiveKernelSection_disjoint :
    Disjoint (Set.range (yOriginSection (sourceCurve a b)))
      (Set.range (positiveKernelSection a b)) :=
  origin_disjoint_affine_section (sourceCurve a b)
    (Spec.map (CommRingCat.ofHom (positiveKernelAffineMap a b).toRingHom))

theorem positive_negativeKernelSection_disjoint :
    Disjoint (Set.range (positiveKernelSection a b))
      (Set.range (negativeKernelSection a b)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have he : Spec.map (CommRingCat.ofHom (positiveKernelAffineMap a b).toRingHom) x =
      Spec.map (CommRingCat.ofHom (negativeKernelAffineMap a b).toRingHom) y := by
    apply (affineChartInclusion (sourceCurve a b)).isOpenEmbedding.injective
    exact hy.symm
  have hm : affineY (sourceCurve a b) ∈
      (Spec.map (CommRingCat.ofHom (positiveKernelAffineMap a b).toRingHom) x).asIdeal := by
    change positiveKernelAffineMap a b (affineY (sourceCurve a b)) ∈ x.asIdeal
    rw [positiveKernelAffineMap_Y]
    exact x.asIdeal.zero_mem
  rw [he] at hm
  change negativeKernelAffineMap a b (affineY (sourceCurve a b)) ∈ y.asIdeal at hm
  rw [negativeKernelAffineMap_Y] at hm
  exact y.isPrime.ne_top (y.asIdeal.eq_top_of_isUnit_mem hm
    ((source_elliptic_units a b).1.neg))

theorem origin_negativeKernelSection_pullback_isEmpty :
    IsEmpty (pullback (yOriginSection (sourceCurve a b)) (negativeKernelSection a b) : Scheme) :=
  Scheme.isEmpty_pullback _ _ (origin_negativeKernelSection_disjoint a b)

theorem origin_positiveKernelSection_pullback_isEmpty :
    IsEmpty (pullback (yOriginSection (sourceCurve a b)) (positiveKernelSection a b) : Scheme) :=
  Scheme.isEmpty_pullback _ _ (origin_positiveKernelSection_disjoint a b)

theorem positive_negativeKernelSection_pullback_isEmpty :
    IsEmpty (pullback (positiveKernelSection a b) (negativeKernelSection a b) : Scheme) :=
  Scheme.isEmpty_pullback _ _ (positive_negativeKernelSection_disjoint a b)

#print axioms origin_negativeKernelSection_disjoint
#print axioms origin_positiveKernelSection_disjoint
#print axioms positive_negativeKernelSection_disjoint
#print axioms positive_negativeKernelSection_pullback_isEmpty
end VasiuICM.DeuringThreeCandidate
