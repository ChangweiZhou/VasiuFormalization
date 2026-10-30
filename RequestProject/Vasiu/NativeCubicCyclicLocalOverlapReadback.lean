import RequestProject.Vasiu.NativeCubicCyclicLocalGluingMaps
import RequestProject.Vasiu.NativeOpenOverlapPullbackCompatibility
import RequestProject.Vasiu.OpenCoverToTwoChartGlue

/-! Actual original cubic-to-glued-quotient morphism. Its overlap compatibility
is derived from the produced image-overlap isomorphism and its source laws;
no global morphism or gluing compatibility is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicLocalGluingMap_overlap :
    (nativeCyclicChartOverlap W n hu P Q 0 1).ι ≫
      (nativeCyclicChartQuotientProjection W n hu P Q hn hb 0 ≫
        nativeCyclicGluedQuotientInclusion W n hu P Q hn hb 0) =
    (nativeCyclicOverlapSwap W n hu P Q 0 1).hom ≫
      (nativeCyclicChartOverlap W n hu P Q 1 0).ι ≫
        (nativeCyclicChartQuotientProjection W n hu P Q hn hb 1 ≫
        nativeCyclicGluedQuotientInclusion W n hu P Q hn hb 1) := by
  have hh := congrArg
    (fun k => nativeCyclicOverlapProjection W n hu P Q hn hb 0 1 ≫ k)
    (twoOpenChartInclusion_overlap (nativeCyclicQuotientGluingArrow W n hu P Q hn hb))
  change nativeCyclicOverlapProjection W n hu P Q hn hb 0 1 ≫
      nativeCyclicQuotientOverlapLeft W n hu P Q hn hb 0 1 ≫
        nativeCyclicGluedQuotientInclusion W n hu P Q hn hb 0 =
    nativeCyclicOverlapProjection W n hu P Q hn hb 0 1 ≫
      nativeCyclicQuotientOverlapRight W n hu P Q hn hb 0 1 ≫
        nativeCyclicGluedQuotientInclusion W n hu P Q hn hb 1 at hh
  rw [nativeCyclicQuotientOverlapLeft_source_assoc,
    nativeCyclicQuotientOverlapRight_source_assoc] at hh
  exact hh


end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicLocalGluingMap_overlap
