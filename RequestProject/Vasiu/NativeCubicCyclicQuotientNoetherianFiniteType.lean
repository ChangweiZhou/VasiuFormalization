import RequestProject.Vasiu.NoetherianAffineAutInvariantQuotientFiniteType
import RequestProject.Vasiu.NativeCubicCyclicGluedProjectionFiniteEtale

/-! Genuine finite type of the same glued cyclic quotient over an explicitly
Noetherian coefficient ring. Each chart uses native Artin--Tate, and the actual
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

theorem nativeCyclicChartQuotientStructure_locallyOfFiniteType_noetherian (b : ZMod n) :
    LocallyOfFiniteType (nativeCyclicChartQuotientStructure W n hu P Q hn hb b) :=
  affineAutInvariantQuotientStructure_locallyOfFiniteType_noetherian
    (nativeCyclicChartStructure W n hu P Q b)
    (nativeCyclicChartAction W n hu P Q hn hb b)

theorem nativeCyclicQuotientChartPairStructure_locallyOfFiniteType_noetherian (b : Fin 2) :
    LocallyOfFiniteType (nativeCyclicQuotientChartPairStructure W n hu P Q hn hb b) := by
  fin_cases b
  · change LocallyOfFiniteType (nativeCyclicChartQuotientStructure W n hu P Q hn hb 0)
    exact nativeCyclicChartQuotientStructure_locallyOfFiniteType_noetherian W n hu P Q hn hb 0
  · change LocallyOfFiniteType (nativeCyclicChartQuotientStructure W n hu P Q hn hb 1)
    exact nativeCyclicChartQuotientStructure_locallyOfFiniteType_noetherian W n hu P Q hn hb 1

theorem nativeCyclicGluedQuotientStructure_locallyOfFiniteType_noetherian :
    LocallyOfFiniteType (nativeCyclicGluedQuotientStructure W n hu P Q hn hb) := by
  apply IsZariskiLocalAtSource.of_openCover
    (nativeCyclicGluedQuotientOpenCover W n hu P Q hn hb)
  intro b
  change LocallyOfFiniteType (nativeCyclicGluedQuotientInclusion W n hu P Q hn hb b ≫
    nativeCyclicGluedQuotientStructure W n hu P Q hn hb)
  rw [nativeCyclicGluedQuotientInclusion_over]
  exact nativeCyclicQuotientChartPairStructure_locallyOfFiniteType_noetherian W n hu P Q hn hb b

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicGluedQuotientStructure_locallyOfFiniteType_noetherian
