import RequestProject.Vasiu.NativeCubicCyclicGluedProjectionFiniteEtale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicGluedQuotientStructure_universallyClosed :
    UniversallyClosed (nativeCyclicGluedQuotientStructure W n hu P Q hn hb) := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  letI : Surjective (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) :=
    (nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb).2.2
  letI : UniversallyClosed (nativeCyclicGluedQuotientProjection W n hu P Q hn hb ≫
      nativeCyclicGluedQuotientStructure W n hu P Q hn hb) := by
    rw [nativeCyclicGluedQuotientProjection_over]
    infer_instance
  exact UniversallyClosed.of_comp_surjective
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (nativeCyclicGluedQuotientStructure W n hu P Q hn hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicGluedQuotientStructure_universallyClosed
