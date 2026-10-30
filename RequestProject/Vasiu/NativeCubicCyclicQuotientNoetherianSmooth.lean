import RequestProject.Vasiu.NoetherianAffineAutInvariantQuotientSmooth
import RequestProject.Vasiu.NativeCubicCyclicAffineChartSmooth
import RequestProject.Vasiu.NativeCubicCyclicQuotientSmoothChartReceiver

/-! Actual smoothness of the SAME glued cyclic quotient over a Noetherian
coefficient ring. No quotient smoothness, chart freeness, or descent witness is
supplied: the original native full basis produces all chart inputs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicChartQuotientStructure_smooth_noetherian (b : ZMod n) :
    Smooth (nativeCyclicChartQuotientStructure W n hu P Q hn hb b) := by
  letI := nativeCyclicChartStructure_smooth W n hu P Q b
  exact affineAutInvariantQuotientStructure_smooth_noetherian
    (nativeCyclicChartStructure W n hu P Q b)
    (nativeCyclicChartAction W n hu P Q hn hb b)
    (nativeCyclicChartGraph W n hu P Q hn hb b)
    (nativeCyclicChartGraph_fst W n hu P Q hn hb b)
    (nativeCyclicChartGraph_snd W n hu P Q hn hb b)
    (nativeCyclicChartGraphs_disjoint W n hu P Q hn hb b)

theorem nativeCyclicGluedQuotientStructure_smooth_noetherian :
    Smooth (nativeCyclicGluedQuotientStructure W n hu P Q hn hb) :=
  nativeCyclicGluedQuotientStructure_smooth_of_chartStructures W n hu P Q hn hb
    (nativeCyclicChartQuotientStructure_smooth_noetherian W n hu P Q hn hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicGluedQuotientStructure_smooth_noetherian
