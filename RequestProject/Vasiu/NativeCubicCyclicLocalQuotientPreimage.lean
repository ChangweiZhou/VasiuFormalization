import RequestProject.Vasiu.NativeCubicCyclicLocalQuotientPreimageCases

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

theorem nativeCyclicLocalQuotientProjection_overlap (b d : Fin 2) (hbd : b ≠ d) :
    nativeCyclicLocalQuotientProjection W n hu P Q hn hb b ⁻¹ᵁ
      (nativeCyclicQuotientGluingArrow W n hu P Q hn hb b).opensRange =
    (nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)).ι ⁻¹ᵁ
      nativeCyclicChartOpen W n hu P Q (d.val : ZMod n) := by
  fin_cases b <;> fin_cases d
  · exact (hbd rfl).elim
  · exact nativeCyclicLocalQuotientProjection_overlap_zero W n hu P Q hn hb
  · exact nativeCyclicLocalQuotientProjection_overlap_one W n hu P Q hn hb
  · exact (hbd rfl).elim

#print axioms nativeCyclicLocalQuotientProjection_overlap
end VasiuICM.WeierstrassCubic
