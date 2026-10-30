import RequestProject.Vasiu.NoetherianAffineInvariantFinitePresentation
import RequestProject.Vasiu.NativeCubicCyclicGluedProjectionFiniteEtale

/-! Genuine finite presentation of the same glued cyclic quotient over an explicitly
Noetherian coefficient ring. Each chart uses native Artin--Tate and Noetherian finite-type-to-presentation, and the actual
produced target open cover supplies source-locality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicChartQuotientStructure_locallyOfFinitePresentation_noetherian (b : ZMod n) :
    LocallyOfFinitePresentation (nativeCyclicChartQuotientStructure W n hu P Q hn hb b) :=
  affineAutInvariantQuotientStructure_locallyOfFinitePresentation_noetherian
    (nativeCyclicChartStructure W n hu P Q b)
    (nativeCyclicChartAction W n hu P Q hn hb b)

theorem nativeCyclicQuotientChartPairStructure_locallyOfFinitePresentation_noetherian (b : Fin 2) :
    LocallyOfFinitePresentation (nativeCyclicQuotientChartPairStructure W n hu P Q hn hb b) := by
  fin_cases b
  · change LocallyOfFinitePresentation (nativeCyclicChartQuotientStructure W n hu P Q hn hb 0)
    exact nativeCyclicChartQuotientStructure_locallyOfFinitePresentation_noetherian W n hu P Q hn hb 0
  · change LocallyOfFinitePresentation (nativeCyclicChartQuotientStructure W n hu P Q hn hb 1)
    exact nativeCyclicChartQuotientStructure_locallyOfFinitePresentation_noetherian W n hu P Q hn hb 1

theorem nativeCyclicGluedQuotientStructure_locallyOfFinitePresentation_noetherian :
    LocallyOfFinitePresentation (nativeCyclicGluedQuotientStructure W n hu P Q hn hb) := by
  apply IsZariskiLocalAtSource.of_openCover
    (nativeCyclicGluedQuotientOpenCover W n hu P Q hn hb)
  intro b
  change LocallyOfFinitePresentation (nativeCyclicGluedQuotientInclusion W n hu P Q hn hb b ≫
    nativeCyclicGluedQuotientStructure W n hu P Q hn hb)
  rw [nativeCyclicGluedQuotientInclusion_over]
  exact nativeCyclicQuotientChartPairStructure_locallyOfFinitePresentation_noetherian W n hu P Q hn hb b

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicGluedQuotientStructure_locallyOfFinitePresentation_noetherian
