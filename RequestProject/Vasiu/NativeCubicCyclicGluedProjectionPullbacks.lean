import RequestProject.Vasiu.NativeCubicCyclicLocalQuotientPreimage
import RequestProject.Vasiu.TwoOpenChartProjectionPreimage

/-! The original source chart is exactly the preimage of its actual glued
quotient chart. Consequently the literal chart squares are pullbacks; no
cartesian or global finite/étale hypothesis is assumed. -/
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

theorem nativeCyclicGluedQuotientProjection_preimage (b : Fin 2) :
    nativeCyclicGluedQuotientProjection W n hu P Q hn hb ⁻¹ᵁ
      (nativeCyclicGluedQuotientInclusion W n hu P Q hn hb b).opensRange =
    nativeCyclicChartOpen W n hu P Q (b.val : ZMod n) := by
  apply twoOpenChartProjection_preimage
    (nativeCyclicQuotientGluingArrow W n hu P Q hn hb)
    (fun d : Fin 2 => nativeCyclicChartOpen W n hu P Q (d.val : ZMod n))
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (nativeCyclicLocalQuotientProjection W n hu P Q hn hb)
    (nativeCyclicLocalQuotientProjection_glued W n hu P Q hn hb)
  · intro x
    have hx : x ∈ (⨆ d : Fin 2, nativeCyclicChartOpen W n hu P Q (d.val : ZMod n)) := by
      rw [nativeCyclicChartOpen_iSup W n hu P Q hn hb]
      trivial
    exact TopologicalSpace.Opens.mem_iSup.mp hx
  · exact nativeCyclicLocalQuotientProjection_overlap W n hu P Q hn hb

theorem nativeCyclicGluedQuotientProjection_isPullback (b : Fin 2) :
    IsPullback (nativeCyclicLocalQuotientProjection W n hu P Q hn hb b)
      (nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)).ι
      (nativeCyclicGluedQuotientInclusion W n hu P Q hn hb b)
      (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) := by
  apply IsOpenImmersion.isPullback _ _ _ _
    (nativeCyclicLocalQuotientProjection_glued W n hu P Q hn hb b)
  simpa only [Scheme.Opens.opensRange_ι] using!
    nativeCyclicGluedQuotientProjection_preimage W n hu P Q hn hb b

theorem nativeCyclicLocalQuotientProjection_finiteEtale_surjective (b : Fin 2) :
    IsFinite (nativeCyclicLocalQuotientProjection W n hu P Q hn hb b) ∧
    Etale (nativeCyclicLocalQuotientProjection W n hu P Q hn hb b) ∧
    Surjective (nativeCyclicLocalQuotientProjection W n hu P Q hn hb b) := by
  have h := nativeCyclicChartQuotientProjection_finiteEtale_surjective
    W n hu P Q hn hb (b.val : ZMod n)
  letI := h.1
  letI := h.2.1
  letI := h.2.2
  unfold nativeCyclicLocalQuotientProjection
  exact ⟨inferInstance, inferInstance, inferInstance⟩

#print axioms nativeCyclicGluedQuotientProjection_preimage
#print axioms nativeCyclicGluedQuotientProjection_isPullback
#print axioms nativeCyclicLocalQuotientProjection_finiteEtale_surjective
end VasiuICM.WeierstrassCubic
