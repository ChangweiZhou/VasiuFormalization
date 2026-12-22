import RequestProject.Vasiu.NativeGoodReductionAbelianModel
import RequestProject.Crystalline.InvertibleMultiplicationEtale

/-! The actual Y chart of the produced good elliptic model contains its
entire origin section. Thus every invertible torsion scheme on that SAME
model is finite étale, with no affine-neighborhood hypothesis supplied. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open WeierstrassCubic WeierstrassCubicYChart
variable {R : Type u} [CommRing R]

theorem ellipticCubicAbelianScheme_torsion_finiteEtale
    (W : WeierstrassCurve R) [W.IsElliptic] (n : ℕ) (hn : IsUnit (n : R)) :
    IsFinite ((ellipticCubicAbelianScheme W).toCommGroupSchemeOver.torsion n).hom ∧
    Etale ((ellipticCubicAbelianScheme W).toCommGroupSchemeOver.torsion n).hom := by
  let G := (ellipticCubicAbelianScheme W).toCommGroupSchemeOver
  letI : SmoothOfRelativeDimension 1 G.hom := projectiveScheme_structure_smoothOfRelativeDimension W
  have he : Set.range G.one.base ⊆ Set.range (inputYChartInclusion W).base := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(Spec.map (CommRingCat.ofHom (yOriginRingHom W))).base x,rfl⟩
  refine ⟨G.isFinite_torsion_of_isUnit n hn, ?_⟩
  exact G.etale_torsion_of_isUnit_of_affineUnitNeighborhood
    (CommRingCat.of (YAffineRing W)) (inputYChartInclusion W)
    (inputYChartInclusion_over W) he 1 n hn

variable (R) [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  (W : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W]
  [WeierstrassCurve.HasGoodReduction R W]

theorem nativeGoodReductionAbelianModel_torsion_finiteEtale
    (n : ℕ) (hn : IsUnit (n : R)) :
    IsFinite ((nativeGoodReductionAbelianModel R W).toCommGroupSchemeOver.torsion n).hom ∧
    Etale ((nativeGoodReductionAbelianModel R W).toCommGroupSchemeOver.torsion n).hom := by
  letI := nativeGoodReduction_integralModel_isElliptic R W
  exact ellipticCubicAbelianScheme_torsion_finiteEtale (WeierstrassCurve.integralModel R W) n hn

end VasiuICM
#print axioms VasiuICM.ellipticCubicAbelianScheme_torsion_finiteEtale
#print axioms VasiuICM.nativeGoodReductionAbelianModel_torsion_finiteEtale
