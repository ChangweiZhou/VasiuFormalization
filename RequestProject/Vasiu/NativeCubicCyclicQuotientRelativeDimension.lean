import RequestProject.Vasiu.SmoothRelativeDimensionEtaleSourceDescent
import RequestProject.Vasiu.NativeCubicCyclicGluedProjectionFiniteEtale
import RequestProject.Vasiu.WeierstrassCubicProjectiveRelativeDimension

/-! Relative dimension one for the SAME produced cyclic quotient, conditional
only on its actual target smoothness. This leaf does not prove smoothness.
Its source relative dimension and finite étale covering are already produced.
The scope is explicitly Type 0, matching the actual quotient construction. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

variable [Smooth (nativeCyclicGluedQuotientStructure W n hu P Q hn hb)]

theorem nativeCyclicGluedQuotientStructure_relativeDimension_of_smooth :
    SmoothOfRelativeDimension 1
      (nativeCyclicGluedQuotientStructure W n hu P Q hn hb) := by
  have hq := nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb
  letI : IsFinite (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) := hq.1
  letI : Etale (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) := hq.2.1
  letI : Surjective (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) := hq.2.2
  letI : SmoothOfRelativeDimension 1
      (nativeCyclicGluedQuotientProjection W n hu P Q hn hb ≫
        nativeCyclicGluedQuotientStructure W n hu P Q hn hb) := by
    rw [nativeCyclicGluedQuotientProjection_over]
    exact projectiveScheme_structure_smoothOfRelativeDimension W
  exact smoothRelativeDimension_of_surjective_affine_etale_source 1
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (nativeCyclicGluedQuotientStructure W n hu P Q hn hb)

#print axioms nativeCyclicGluedQuotientStructure_relativeDimension_of_smooth
end VasiuICM.WeierstrassCubic
