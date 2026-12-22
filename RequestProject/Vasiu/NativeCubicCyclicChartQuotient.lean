import RequestProject.Vasiu.NativeCubicCyclicAffineChart
import RequestProject.Vasiu.AffineAutInvariantQuotientGeometry

/-! Universe-0 specialization for the original arithmetic universal-family tower.
The independently proved universe-general cover/action/graph results are unchanged.

Actual local finite étale cyclic quotients of the two native affine opens.
These are the spectra of the actual invariant global-section rings, retaining
the original coefficient base. Global gluing/elliptic descent is not asserted. -/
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
variable (b : ZMod n)

def nativeCyclicChartQuotient : Scheme :=
  affineAutInvariantQuotient (nativeCyclicChartStructure W n hu P Q b)
    (nativeCyclicChartAction W n hu P Q hn hb b)

def nativeCyclicChartQuotientProjection :
    (nativeCyclicChartOpen W n hu P Q b).toScheme ⟶
      nativeCyclicChartQuotient W n hu P Q hn hb b :=
  affineAutInvariantQuotientProjection (nativeCyclicChartStructure W n hu P Q b)
    (nativeCyclicChartAction W n hu P Q hn hb b)

def nativeCyclicChartQuotientStructure :
    nativeCyclicChartQuotient W n hu P Q hn hb b ⟶ Spec (.of R) :=
  affineAutInvariantQuotientStructure (nativeCyclicChartStructure W n hu P Q b)
    (nativeCyclicChartAction W n hu P Q hn hb b)

@[reassoc] theorem nativeCyclicChartQuotientProjection_over :
    nativeCyclicChartQuotientProjection W n hu P Q hn hb b ≫
      nativeCyclicChartQuotientStructure W n hu P Q hn hb b =
        nativeCyclicChartStructure W n hu P Q b :=
  affineAutInvariantQuotientProjection_over _ _

theorem nativeCyclicChartQuotientProjection_finiteEtale_surjective :
    IsFinite (nativeCyclicChartQuotientProjection W n hu P Q hn hb b) ∧
      Etale (nativeCyclicChartQuotientProjection W n hu P Q hn hb b) ∧
      Surjective (nativeCyclicChartQuotientProjection W n hu P Q hn hb b) :=
  affineAutInvariantQuotientProjection_finiteEtale_surjective
    (nativeCyclicChartStructure W n hu P Q b)
    (nativeCyclicChartAction W n hu P Q hn hb b)
    (nativeCyclicChartGraph W n hu P Q hn hb b)
    (nativeCyclicChartGraph_fst W n hu P Q hn hb b)
    (nativeCyclicChartGraph_snd W n hu P Q hn hb b)
    (nativeCyclicChartGraphs_disjoint W n hu P Q hn hb b)

#print axioms nativeCyclicChartQuotientProjection_over
#print axioms nativeCyclicChartQuotientProjection_finiteEtale_surjective
end VasiuICM.WeierstrassCubic
