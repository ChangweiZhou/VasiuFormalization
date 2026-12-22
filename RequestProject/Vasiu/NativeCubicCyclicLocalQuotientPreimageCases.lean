import RequestProject.Vasiu.NativeCubicCyclicLocalQuotientGluedReadback
import RequestProject.Vasiu.IndexedOpenMorphismPreimageTransport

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

theorem nativeCyclicLocalQuotientProjection_overlap_zero :
    nativeCyclicLocalQuotientProjection W n hu P Q hn hb 0 ⁻¹ᵁ
      (nativeCyclicQuotientGluingArrow W n hu P Q hn hb 0).opensRange =
    (nativeCyclicChartOpen W n hu P Q ((0 : ℕ) : ZMod n)).ι ⁻¹ᵁ
      nativeCyclicChartOpen W n hu P Q ((1 : ℕ) : ZMod n) := by
  change (nativeCyclicChartQuotientProjection W n hu P Q hn hb ((0 : ℕ) : ZMod n) ≫
      eqToHom (congrArg (nativeCyclicChartQuotient W n hu P Q hn hb)
        (show ((0 : ℕ) : ZMod n) = 0 from Nat.cast_zero))) ⁻¹ᵁ
    (nativeCyclicQuotientOverlap W n hu P Q hn hb 0 1).ι.opensRange = _
  rw [Scheme.Opens.opensRange_ι]
  apply indexedOpenMorphism_preimage_transport
    (nativeCyclicChartOpen W n hu P Q)
    (nativeCyclicChartQuotient W n hu P Q hn hb)
    (nativeCyclicChartQuotientProjection W n hu P Q hn hb)
    (show ((0 : ℕ) : ZMod n) = 0 from Nat.cast_zero)
  exact (nativeCyclicQuotientOverlap_preimage W n hu P Q hn hb 0 1).trans
    (congrArg (fun c : ZMod n => (nativeCyclicChartOpen W n hu P Q 0).ι ⁻¹ᵁ
      nativeCyclicChartOpen W n hu P Q c)
      (show (1 : ZMod n) = ((1 : ℕ) : ZMod n) from Nat.cast_one.symm))

theorem nativeCyclicLocalQuotientProjection_overlap_one :
    nativeCyclicLocalQuotientProjection W n hu P Q hn hb 1 ⁻¹ᵁ
      (nativeCyclicQuotientGluingArrow W n hu P Q hn hb 1).opensRange =
    (nativeCyclicChartOpen W n hu P Q ((1 : ℕ) : ZMod n)).ι ⁻¹ᵁ
      nativeCyclicChartOpen W n hu P Q ((0 : ℕ) : ZMod n) := by
  change (nativeCyclicChartQuotientProjection W n hu P Q hn hb ((1 : ℕ) : ZMod n) ≫
      eqToHom (congrArg (nativeCyclicChartQuotient W n hu P Q hn hb)
        (show ((1 : ℕ) : ZMod n) = 1 from Nat.cast_one))) ⁻¹ᵁ
    ((nativeCyclicQuotientOverlapIso W n hu P Q hn hb 0 1).hom ≫
      (nativeCyclicQuotientOverlap W n hu P Q hn hb 1 0).ι).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
  apply indexedOpenMorphism_preimage_transport
    (nativeCyclicChartOpen W n hu P Q)
    (nativeCyclicChartQuotient W n hu P Q hn hb)
    (nativeCyclicChartQuotientProjection W n hu P Q hn hb)
    (show ((1 : ℕ) : ZMod n) = 1 from Nat.cast_one)
  exact (nativeCyclicQuotientOverlap_preimage W n hu P Q hn hb 1 0).trans
    (congrArg (fun c : ZMod n => (nativeCyclicChartOpen W n hu P Q 1).ι ⁻¹ᵁ
      nativeCyclicChartOpen W n hu P Q c)
      (show (0 : ZMod n) = ((0 : ℕ) : ZMod n) from Nat.cast_zero.symm))

#print axioms nativeCyclicLocalQuotientProjection_overlap_zero
#print axioms nativeCyclicLocalQuotientProjection_overlap_one
end VasiuICM.WeierstrassCubic
