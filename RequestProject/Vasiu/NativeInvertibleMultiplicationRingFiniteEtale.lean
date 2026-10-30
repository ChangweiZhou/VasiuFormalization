import RequestProject.Vasiu.WeierstrassCubicProjectiveRelativeDimension
import RequestProject.Vasiu.WeierstrassCubicProper
import RequestProject.Crystalline.InvertibleMultiplicationEtale

/-! Finite étale multiplication on the original native elliptic curve over
an arbitrary coefficient ring. The actual Y chart contains the origin. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]

theorem nativeMultiplication_ring_etale (n : ℕ) (hn : IsUnit (n : R)) :
    Etale ((projectiveCommGroupScheme W).mulByN n) := by
  let G := projectiveCommGroupScheme W
  letI : SmoothOfRelativeDimension 1 G.hom :=
    projectiveScheme_structure_smoothOfRelativeDimension W
  have he : Set.range G.one.base ⊆ Set.range (inputYChartInclusion W).base := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(Spec.map (CommRingCat.ofHom (yOriginRingHom W))).base x,rfl⟩
  exact G.etale_mulByN_of_isUnit_of_affineUnitNeighborhood
    (CommRingCat.of (YAffineRing W)) (inputYChartInclusion W)
    (inputYChartInclusion_over W) he 1 n hn

theorem nativeMultiplication_ring_isFinite (n : ℕ) (hn : IsUnit (n : R)) :
    IsFinite ((projectiveCommGroupScheme W).mulByN n) := by
  let G := projectiveCommGroupScheme W
  letI : IsProper G.hom := structureMorphism_isProper W
  letI : SmoothOfRelativeDimension 1 G.hom :=
    projectiveScheme_structure_smoothOfRelativeDimension W
  letI : Smooth G.hom := SmoothOfRelativeDimension.smooth (n := 1) _
  exact G.isFinite_mulByN_of_isUnit n hn

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeMultiplication_ring_etale
#print axioms VasiuICM.WeierstrassCubic.nativeMultiplication_ring_isFinite
