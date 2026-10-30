import RequestProject.Vasiu.NativeCubicCyclicQuotientNoetherianFiniteType
import RequestProject.Vasiu.NativeCubicCyclicGluedQuotientUniversallyClosed
import RequestProject.Vasiu.NativeCubicCyclicGluedQuotientSeparated

/-! Actual properness of the same glued cyclic quotient, with the Noetherian
coefficient hypothesis retained explicitly. No smoothness is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicGluedQuotientStructure_isProper_noetherian :
    IsProper (nativeCyclicGluedQuotientStructure W n hu P Q hn hb) := by
  letI := nativeCyclicGluedQuotientStructure_locallyOfFiniteType_noetherian W n hu P Q hn hb
  letI := nativeCyclicGluedQuotientStructure_universallyClosed W n hu P Q hn hb
  letI := nativeCyclicGluedQuotientStructure_isSeparated W n hu P Q hn hb
  exact {}

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicGluedQuotientStructure_isProper_noetherian
