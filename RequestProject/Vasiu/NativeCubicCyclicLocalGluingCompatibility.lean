import RequestProject.Vasiu.NativeCubicCyclicLocalOverlapReadback
import RequestProject.Vasiu.NativeCubicCyclicSourceIndexReadbacks
import RequestProject.Vasiu.PullbackCocycleTransport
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

theorem nativeCyclicLocalGluingMap_compatibility (i j : Fin 2) :
    pullback.fst ((nativeCyclicSourceOpenCover W n hu P Q hn hb).f i)
      ((nativeCyclicSourceOpenCover W n hu P Q hn hb).f j) ≫
        nativeCyclicLocalGluingMap W n hu P Q hn hb i =
    pullback.snd ((nativeCyclicSourceOpenCover W n hu P Q hn hb).f i)
      ((nativeCyclicSourceOpenCover W n hu P Q hn hb).f j) ≫
        nativeCyclicLocalGluingMap W n hu P Q hn hb j := by
  have h01 : pullback.fst (nativeCyclicChartOpen W n hu P Q 0).ι
      (nativeCyclicChartOpen W n hu P Q 1).ι ≫ (nativeCyclicChartQuotientProjection W n hu P Q hn hb 0 ≫
        nativeCyclicGluedQuotientInclusion W n hu P Q hn hb 0) =
    pullback.snd (nativeCyclicChartOpen W n hu P Q 0).ι
      (nativeCyclicChartOpen W n hu P Q 1).ι ≫ (nativeCyclicChartQuotientProjection W n hu P Q hn hb 1 ≫
        nativeCyclicGluedQuotientInclusion W n hu P Q hn hb 1) :=
    nativeOpenOverlap_pullback_compatibility _ _ _ _
      (nativeCyclicLocalGluingMap_overlap W n hu P Q hn hb)
  have h01' : pullback.fst
      ((nativeCyclicSourceOpenCover W n hu P Q hn hb).f (0 : Fin 2))
      ((nativeCyclicSourceOpenCover W n hu P Q hn hb).f (1 : Fin 2)) ≫
        nativeCyclicLocalGluingMap W n hu P Q hn hb 0 =
    pullback.snd ((nativeCyclicSourceOpenCover W n hu P Q hn hb).f (0 : Fin 2))
      ((nativeCyclicSourceOpenCover W n hu P Q hn hb).f (1 : Fin 2)) ≫
        nativeCyclicLocalGluingMap W n hu P Q hn hb 1 := by
    rw [nativeCyclicLocalGluingMap_zero, nativeCyclicLocalGluingMap_one]
    exact pullback_cocycle_transport _ _ _ _
      (nativeCyclicSourceZeroMap W n hu P Q hn hb)
      (nativeCyclicSourceOneMap W n hu P Q hn hb)
      (nativeCyclicSourceZeroMap_over W n hu P Q hn hb)
      (nativeCyclicSourceOneMap_over W n hu P Q hn hb) _ _ h01
  fin_cases i <;> fin_cases j
  · exact pullback_cocycle_self _ _
  · exact h01'
  · exact pullback_cocycle_symm _ _ _ _ h01'
  · exact pullback_cocycle_self _ _

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicLocalGluingMap_compatibility
