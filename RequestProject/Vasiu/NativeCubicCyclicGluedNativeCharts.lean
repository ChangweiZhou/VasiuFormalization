import RequestProject.Vasiu.NativeCubicCyclicGluedProjectionPullbacks

/-! The SAME glued quotient chart maps with the original native quotient
objects as domains. The explicit eqToHom is only the proven Fin2 scalar-index
identification; no replacement quotient or source chart is chosen. -/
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

def nativeCyclicGluedNativeChartInclusion (b : Fin 2) :
    nativeCyclicChartQuotient W n hu P Q hn hb (b.val : ZMod n) ⟶
      nativeCyclicGluedQuotient W n hu P Q hn hb :=
  eqToHom (nativeCyclicQuotientChartPair_eq W n hu P Q hn hb b).symm ≫
    nativeCyclicGluedQuotientInclusion W n hu P Q hn hb b

instance nativeCyclicGluedNativeChartInclusion_isOpenImmersion (b : Fin 2) :
    IsOpenImmersion (nativeCyclicGluedNativeChartInclusion W n hu P Q hn hb b) := by
  unfold nativeCyclicGluedNativeChartInclusion
  infer_instance

@[reassoc] theorem nativeCyclicGluedNativeChartInclusion_projection (b : Fin 2) :
    nativeCyclicChartQuotientProjection W n hu P Q hn hb (b.val : ZMod n) ≫
      nativeCyclicGluedNativeChartInclusion W n hu P Q hn hb b =
    (nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)).ι ≫
      nativeCyclicGluedQuotientProjection W n hu P Q hn hb := by
  simpa only [nativeCyclicLocalQuotientProjection, nativeCyclicGluedNativeChartInclusion,
    Category.assoc] using
    (nativeCyclicLocalQuotientProjection_glued W n hu P Q hn hb b).symm

theorem nativeCyclicGluedNativeChartInclusion_preimage (b : Fin 2) :
    nativeCyclicGluedQuotientProjection W n hu P Q hn hb ⁻¹ᵁ
      (nativeCyclicGluedNativeChartInclusion W n hu P Q hn hb b).opensRange =
    nativeCyclicChartOpen W n hu P Q (b.val : ZMod n) := by
  unfold nativeCyclicGluedNativeChartInclusion
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact nativeCyclicGluedQuotientProjection_preimage W n hu P Q hn hb b

#print axioms nativeCyclicGluedNativeChartInclusion_projection
#print axioms nativeCyclicGluedNativeChartInclusion_preimage
end VasiuICM.WeierstrassCubic
