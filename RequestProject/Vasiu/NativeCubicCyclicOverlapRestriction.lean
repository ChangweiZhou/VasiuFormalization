import RequestProject.Vasiu.NativeCubicCyclicQuotientOverlap
import RequestProject.Vasiu.SaturatedOpenRestrictedGraphs
import RequestProject.Vasiu.AffineAutInvariantQuotientInvariance

/-! Universe-0 literal quotient restriction and overlap action. Labels use
the inverse convention of the actual quotient fibre graphs. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

def nativeCyclicOverlapProjection (b d : ZMod n) :
    (nativeCyclicChartOverlap W n hu P Q b d).toScheme ⟶
      (nativeCyclicQuotientOverlap W n hu P Q hn hb b d).toScheme :=
  saturatedOpenRestriction (nativeCyclicChartQuotientProjection W n hu P Q hn hb b)
    _ _ (nativeCyclicQuotientOverlap_preimage W n hu P Q hn hb b d)

@[reassoc] theorem nativeCyclicOverlapProjection_over (b d : ZMod n) :
    nativeCyclicOverlapProjection W n hu P Q hn hb b d ≫
      (nativeCyclicQuotientOverlap W n hu P Q hn hb b d).ι =
    (nativeCyclicChartOverlap W n hu P Q b d).ι ≫
      nativeCyclicChartQuotientProjection W n hu P Q hn hb b :=
  saturatedOpenRestriction_over _ _ _ _

def nativeCyclicOverlapActionMap (b d : ZMod n) (c : Multiplicative (ZMod n)) :
    (nativeCyclicChartOverlap W n hu P Q b d).toScheme ⟶
      (nativeCyclicChartOverlap W n hu P Q b d).toScheme :=
  stableOpenMap (nativeCyclicChartOverlap W n hu P Q b d)
    (nativeCyclicChartAction W n hu P Q hn hb b c⁻¹).asIso.hom.left
    (nativeCyclicChartOverlap_stable W n hu P Q hn hb b d c⁻¹)

@[reassoc] theorem nativeCyclicOverlapActionMap_ι (b d : ZMod n)
    (c : Multiplicative (ZMod n)) :
    nativeCyclicOverlapActionMap W n hu P Q hn hb b d c ≫
      (nativeCyclicChartOverlap W n hu P Q b d).ι =
    (nativeCyclicChartOverlap W n hu P Q b d).ι ≫
      (nativeCyclicChartAction W n hu P Q hn hb b c⁻¹).asIso.hom.left :=
  stableOpenMap_ι _ _ _

@[reassoc] theorem nativeCyclicOverlapProjection_invariant (b d : ZMod n)
    (c : Multiplicative (ZMod n)) :
    nativeCyclicOverlapActionMap W n hu P Q hn hb b d c ≫
      nativeCyclicOverlapProjection W n hu P Q hn hb b d =
        nativeCyclicOverlapProjection W n hu P Q hn hb b d :=
  stableOpenMap_quotient _ _ _ _ _
    (affineAutInvariantQuotientProjection_invariant
      (nativeCyclicChartStructure W n hu P Q b)
      (nativeCyclicChartAction W n hu P Q hn hb b) c⁻¹) _

theorem nativeCyclicOverlapProjection_finiteEtale_surjective (b d : ZMod n) :
    IsFinite (nativeCyclicOverlapProjection W n hu P Q hn hb b d) ∧
      Etale (nativeCyclicOverlapProjection W n hu P Q hn hb b d) ∧
      Surjective (nativeCyclicOverlapProjection W n hu P Q hn hb b d) := by
  have hq := nativeCyclicChartQuotientProjection_finiteEtale_surjective W n hu P Q hn hb b
  letI := hq.1
  letI := hq.2.1
  letI := hq.2.2
  unfold nativeCyclicOverlapProjection
  exact ⟨inferInstance,inferInstance,inferInstance⟩

#print axioms nativeCyclicOverlapProjection_over
#print axioms nativeCyclicOverlapProjection_invariant
#print axioms nativeCyclicOverlapProjection_finiteEtale_surjective
end VasiuICM.WeierstrassCubic
