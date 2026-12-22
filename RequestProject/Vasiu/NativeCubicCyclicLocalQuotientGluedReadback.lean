import RequestProject.Vasiu.NativeCubicCyclicGluedProjection

/-! The actual local chart quotient maps and their exact preimages of the
gluing overlap arrows. The latter are the already proved saturated overlaps. -/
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

@[reassoc] theorem nativeCyclicLocalQuotientProjection_glued (b : Fin 2) :
    (nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)).ι ≫
      nativeCyclicGluedQuotientProjection W n hu P Q hn hb =
    nativeCyclicLocalQuotientProjection W n hu P Q hn hb b ≫
      nativeCyclicGluedQuotientInclusion W n hu P Q hn hb b :=
  nativeCyclicGluedQuotientProjection_chart W n hu P Q hn hb b

#print axioms nativeCyclicLocalQuotientProjection_glued
end VasiuICM.WeierstrassCubic
