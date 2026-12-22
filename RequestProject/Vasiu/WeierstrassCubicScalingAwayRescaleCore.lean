import RequestProject.Vasiu.WeierstrassCubicScalingYChartRescaleCore

/-!
# Abstract composition with a homogeneous denominator adjustment

The localization homomorphism is a parameter. Only its action on the given
representative is used, so the composition normalization is checked before
either graded ring or chart map is specialized.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.ScalingAwayRescaleCore

open HomogeneousLocalization

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {σ τ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
variable [SetLike τ S] [AddSubgroupClass τ S]
variable (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

theorem comp_one (s : R) (t : S) (φ : Away 𝒜 s →+* Away ℬ t)
    (hs : s ∈ 𝒜 1) (ht : t ∈ ℬ 1)
    (g x : S) (hg : g ∈ ℬ 0) (hx : x = t * g) (hxm : x ∈ ℬ 1)
    (a : R) (b : S) (ha : a ∈ 𝒜 1) (hb : b ∈ ℬ 1)
    (hφ : φ (Away.mk 𝒜 hs 1 a (by simpa using! ha)) =
      Away.mk ℬ ht 1 b (by simpa using! hb)) :
    ((awayMap ℬ hg hx).comp φ) (Away.mk 𝒜 hs 1 a (by simpa using! ha)) =
      Away.mk ℬ hxm 1 (b * g)
        (by simpa using! (SetLike.mul_mem_graded hb hg)) := by
  change awayMap ℬ hg hx (φ (Away.mk 𝒜 hs 1 a (by simpa using! ha))) = _
  rw [hφ]
  exact ScalingYChartRescaleCore.awayMap_one ℬ t ht g x hg hx hxm b hb

theorem comp_fromZero (s : R) (t : S) (φ : Away 𝒜 s →+* Away ℬ t)
    (g x : S) (hg : g ∈ ℬ 0) (hx : x = t * g)
    (a : 𝒜 0) (b : ℬ 0)
    (hφ : φ (fromZeroRingHom 𝒜 (Submonoid.powers s) a) =
      fromZeroRingHom ℬ (Submonoid.powers t) b) :
    ((awayMap ℬ hg hx).comp φ) (fromZeroRingHom 𝒜 (Submonoid.powers s) a) =
      fromZeroRingHom ℬ (Submonoid.powers x) b := by
  change awayMap ℬ hg hx (φ (fromZeroRingHom 𝒜 (Submonoid.powers s) a)) = _
  rw [hφ]
  exact awayMap_fromZeroRingHom ℬ hg hx b

end VasiuICM.WeierstrassCubic.ScalingAwayRescaleCore

#print axioms VasiuICM.WeierstrassCubic.ScalingAwayRescaleCore.comp_one
#print axioms VasiuICM.WeierstrassCubic.ScalingAwayRescaleCore.comp_fromZero
