import RequestProject.Vasiu.NativeCubicFiniteTranslationTrace

/-! Produces a genuine common affine regular open;
no denominator or point-comparison premise is supplied. The standard affine
basis construction itself chooses an actual principal localization. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
open RationalExtension
variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
local instance traceCommonOpenSourceIntegral : IsIntegral (projectiveScheme W) :=
  projectiveScheme_isIntegral W
local instance traceCommonOpenCoordinateDomain : IsDomain (AffineCoordinateRing W) :=
  inferInstanceAs (IsDomain W.toAffine.CoordinateRing)

/-- All translated affine coordinates are simultaneously regular on an actual
nonempty affine open containing the original generic point. -/
theorem exists_traceCommonAffineOpen {ι : Type v} [Finite ι]
    (P : ι → W.toAffine.Point) :
    ∃ A : CommRingCat.{u}, ∃ j : Spec A ⟶ projectiveScheme W,
      IsOpenImmersion j ∧
      _root_.genericPoint (projectiveScheme W) ∈ Set.range j ∧
      ∀ i, Set.range (j ≫ (affinePointTranslationIso W (P i)).hom) ⊆
        Set.range (affineChartInclusion W) := by
  let U : (projectiveScheme W).Opens :=
    ⟨⋂ i, ((affinePointTranslationIso W (P i)).hom ⁻¹ᵁ
      (affineChartInclusion W).opensRange).1,
      isOpen_iInter_of_finite (fun i =>
        ((affinePointTranslationIso W (P i)).hom ⁻¹ᵁ
          (affineChartInclusion W).opensRange).isOpen)⟩
  have hg : _root_.genericPoint (projectiveScheme W) ∈ U := by
    change _root_.genericPoint (projectiveScheme W) ∈ ⋂ i,
      ((affinePointTranslationIso W (P i)).hom ⁻¹ᵁ
        (affineChartInclusion W).opensRange).1
    apply Set.mem_iInter.mpr
    intro i
    change (affinePointTranslationIso W (P i)).hom
      (_root_.genericPoint (projectiveScheme W)) ∈ (affineChartInclusion W).opensRange
    rw [dominant_genericPoint]
    exact Scheme.Hom.mem_opensRange.mpr
      (genericPoint_mem_openImmersion_range (affineChartInclusion W))
  obtain ⟨A,j,hj,hg,hU⟩ := Scheme.exists_affine_mem_range_and_range_subset hg
  refine ⟨A,j,hj,hg,?_⟩
  intro i y hy
  obtain ⟨x,rfl⟩ := hy
  apply Scheme.Hom.mem_opensRange.mp
  exact Set.mem_iInter.mp (hU ⟨x,rfl⟩) i

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.exists_traceCommonAffineOpen
