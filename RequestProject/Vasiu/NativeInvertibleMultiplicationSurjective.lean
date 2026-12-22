import RequestProject.Vasiu.WeierstrassCubicProjectiveRelativeDimension
import RequestProject.Vasiu.WeierstrassCubicProper
import RequestProject.Vasiu.WeierstrassCubicIntegral
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Actual native multiplication by an invertible integer is finite, étale
and surjective on an elliptic Weierstrass curve over a field. Surjectivity
uses its nonempty clopen image in the actual connected projective curve,
not a rank or isogeny assumption. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

 theorem nativeMultiplication_etale (n : ℕ) (hn : IsUnit (n : K)) :
    Etale ((projectiveCommGroupScheme W).mulByN n) := by
  let G := projectiveCommGroupScheme W
  letI : SmoothOfRelativeDimension 1 G.hom :=
    projectiveScheme_structure_smoothOfRelativeDimension W
  have he : Set.range G.one.base ⊆ Set.range (inputYChartInclusion W).base := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(Spec.map (CommRingCat.ofHom (yOriginRingHom W))).base x, rfl⟩
  exact G.etale_mulByN_of_isUnit_of_affineUnitNeighborhood
    (CommRingCat.of (YAffineRing W)) (inputYChartInclusion W)
    (inputYChartInclusion_over W) he 1 n hn

 theorem nativeMultiplication_isFinite (n : ℕ) (hn : IsUnit (n : K)) :
    IsFinite ((projectiveCommGroupScheme W).mulByN n) := by
  letI : IsProper (projectiveCommGroupScheme W).hom := structureMorphism_isProper W
  exact (projectiveCommGroupScheme W).isFinite_mulByN_of_isUnit n hn

 theorem nativeMultiplication_surjective (n : ℕ) (hn : IsUnit (n : K)) :
    Surjective ((projectiveCommGroupScheme W).mulByN n) := by
  let f := (projectiveCommGroupScheme W).mulByN n
  letI : IsFinite f := nativeMultiplication_isFinite W n hn
  letI : Etale f := nativeMultiplication_etale W n hn
  letI : IsIntegral (projectiveScheme W) := projectiveScheme_isIntegral W
  letI : PreconnectedSpace (projectiveCommGroupScheme W).carrier := by
    change PreconnectedSpace (projectiveScheme W)
    infer_instance
  have hcl : IsClopen (Set.range f) :=
    ⟨f.isClosedMap.isClosed_range, f.isOpenMap.isOpen_range⟩
  let x := yOriginSection W (IsLocalRing.closedPoint K)
  have hu : Set.range f = Set.univ := hcl.eq_univ ⟨f x, x, rfl⟩
  constructor
  intro y
  have hy : y ∈ Set.range f := by rw [hu]; trivial
  exact hy

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeMultiplication_etale
#print axioms VasiuICM.WeierstrassCubic.nativeMultiplication_isFinite
#print axioms VasiuICM.WeierstrassCubic.nativeMultiplication_surjective
