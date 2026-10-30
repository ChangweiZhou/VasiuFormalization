import RequestProject.Vasiu.NativeCubicCyclicGluedProjectionFiniteEtale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Source-locality for the SAME glued quotient and its actual produced cover.
Smoothness of its local quotient structures remains an explicit pending input;
no global smoothness/descent theorem is asserted without that input. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicGluedQuotientStructure_smooth_of_chartStructures
    (hs : ∀ b : ZMod n, Smooth (nativeCyclicChartQuotientStructure W n hu P Q hn hb b)) :
    Smooth (nativeCyclicGluedQuotientStructure W n hu P Q hn hb) := by
  have hpair (b : Fin 2) :
      Smooth (nativeCyclicQuotientChartPairStructure W n hu P Q hn hb b) := by
    fin_cases b
    · change Smooth (nativeCyclicChartQuotientStructure W n hu P Q hn hb 0)
      exact hs 0
    · change Smooth (nativeCyclicChartQuotientStructure W n hu P Q hn hb 1)
      exact hs 1
  apply IsZariskiLocalAtSource.of_openCover
    (nativeCyclicGluedQuotientOpenCover W n hu P Q hn hb)
  intro b
  change Smooth (nativeCyclicGluedQuotientInclusion W n hu P Q hn hb b ≫
    nativeCyclicGluedQuotientStructure W n hu P Q hn hb)
  rw [nativeCyclicGluedQuotientInclusion_over]
  exact hpair b

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicGluedQuotientStructure_smooth_of_chartStructures
