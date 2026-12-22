import RequestProject.Vasiu.NativeCubicCyclicQuotientOverlapIso

/-! Literal open embeddings of the common quotient overlap into the two
actual chart quotients, with the original source projection readbacks. -/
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

def nativeCyclicQuotientOverlapLeft (b d : ZMod n) :
    (nativeCyclicQuotientOverlap W n hu P Q hn hb b d).toScheme ⟶
      nativeCyclicChartQuotient W n hu P Q hn hb b :=
  (nativeCyclicQuotientOverlap W n hu P Q hn hb b d).ι

def nativeCyclicQuotientOverlapRight (b d : ZMod n) :
    (nativeCyclicQuotientOverlap W n hu P Q hn hb b d).toScheme ⟶
      nativeCyclicChartQuotient W n hu P Q hn hb d :=
  (nativeCyclicQuotientOverlapIso W n hu P Q hn hb b d).hom ≫
    (nativeCyclicQuotientOverlap W n hu P Q hn hb d b).ι

instance nativeCyclicQuotientOverlapLeft_isOpenImmersion (b d : ZMod n) :
    IsOpenImmersion (nativeCyclicQuotientOverlapLeft W n hu P Q hn hb b d) := by
  unfold nativeCyclicQuotientOverlapLeft
  infer_instance

instance nativeCyclicQuotientOverlapRight_isOpenImmersion (b d : ZMod n) :
    IsOpenImmersion (nativeCyclicQuotientOverlapRight W n hu P Q hn hb b d) := by
  unfold nativeCyclicQuotientOverlapRight
  infer_instance

@[reassoc] theorem nativeCyclicQuotientOverlapLeft_source (b d : ZMod n) :
    nativeCyclicOverlapProjection W n hu P Q hn hb b d ≫
      nativeCyclicQuotientOverlapLeft W n hu P Q hn hb b d =
    (nativeCyclicChartOverlap W n hu P Q b d).ι ≫
      nativeCyclicChartQuotientProjection W n hu P Q hn hb b :=
  nativeCyclicOverlapProjection_over W n hu P Q hn hb b d

@[reassoc] theorem nativeCyclicQuotientOverlapRight_source (b d : ZMod n) :
    nativeCyclicOverlapProjection W n hu P Q hn hb b d ≫
      nativeCyclicQuotientOverlapRight W n hu P Q hn hb b d =
    (nativeCyclicOverlapSwap W n hu P Q b d).hom ≫
      (nativeCyclicChartOverlap W n hu P Q d b).ι ≫
        nativeCyclicChartQuotientProjection W n hu P Q hn hb d := by
  unfold nativeCyclicQuotientOverlapRight
  rw [nativeCyclicQuotientOverlapIso_hom_assoc,
    nativeCyclicOverlapProjection_over]

#print axioms nativeCyclicQuotientOverlapLeft_source
#print axioms nativeCyclicQuotientOverlapRight_source
end VasiuICM.WeierstrassCubic
