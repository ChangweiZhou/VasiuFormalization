import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-! # Degree-zero denominator adjustment for one homogeneous fraction -/

noncomputable section
namespace VasiuICM.WeierstrassCubic.ScalingYChartRescaleCore

open HomogeneousLocalization

universe u
variable {R : Type u} [CommRing R]
variable {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem awayMap_one (s : R) (hs : s ∈ 𝒜 1) (g x : R)
    (hg : g ∈ 𝒜 0) (hx : x = s * g) (hxm : x ∈ 𝒜 1)
    (a : R) (ha : a ∈ 𝒜 1) :
    awayMap 𝒜 hg hx (Away.mk 𝒜 hs 1 a (by simpa using! ha)) =
      Away.mk 𝒜 hxm 1 (a * g)
        (by simpa using! (SetLike.mul_mem_graded ha hg)) := by
  simpa only [one_smul, pow_one] using!
    awayMap_mk 𝒜 hg hx 1 hs a (by simpa using! ha)

end VasiuICM.WeierstrassCubic.ScalingYChartRescaleCore

#print axioms VasiuICM.WeierstrassCubic.ScalingYChartRescaleCore.awayMap_one
