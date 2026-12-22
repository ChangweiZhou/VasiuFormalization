import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Graded-localization naturality used by projective scaling

This proof is stated for abstract graded rings. Its specialization to the
constructed cubic quotients therefore does not ask the kernel to unfold
their quotient-grading construction inside a fraction comparison.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.ScalingLocalizationCore

open HomogeneousLocalization

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {σ τ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
variable [SetLike τ S] [AddSubgroupClass τ S]
variable (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
variable (f : R →+* S) (hf : ∀ n a, a ∈ 𝒜 n → f a ∈ ℬ n)

private theorem powers_le (s : R) (t : S) (hst : f s = t) :
    Submonoid.powers s ≤ (Submonoid.powers t).comap f := by
  rintro a ⟨n, rfl⟩
  change f (s ^ n) ∈ Submonoid.powers t
  rw [map_pow, hst]
  exact ⟨n, rfl⟩

/-- The graded ring hom given by `f` and `hf` (Mathlib v4.31.0 `HomogeneousLocalization.map`
takes a bundled `GradedRingHom`). -/
def gradedHom : 𝒜 →+*ᵍ ℬ :=
  { f with map_mem := fun {i x} hx => hf i x hx }

def mapAway (s : R) (t : S) (hst : f s = t) : Away 𝒜 s →+* Away ℬ t :=
  HomogeneousLocalization.map (gradedHom 𝒜 ℬ f hf) (powers_le f s t hst)

private theorem mapAway_mk (s : R) (t : S) (hst : f s = t)
    (n : ℕ) (a : 𝒜 n) (i : ℕ) (hi : s ^ i ∈ 𝒜 n) :
    mapAway 𝒜 ℬ f hf s t hst
      (HomogeneousLocalization.mk ⟨n, a, ⟨s ^ i, hi⟩, ⟨i, rfl⟩⟩) =
        HomogeneousLocalization.mk (𝒜 := ℬ) (x := Submonoid.powers t)
          ⟨n, ⟨f a, hf _ _ a.property⟩,
            ⟨t ^ i, by simpa only [map_pow, hst] using! hf _ _ hi⟩,
            ⟨i, rfl⟩⟩ := by
  rw [mapAway, HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext (Submonoid.powers t) ?_ ?_ ?_
  · rfl
  · rfl
  · change f (s ^ i) = t ^ i
    rw [map_pow, hst]

private theorem awayMap_mk_fraction {d : ℕ} {s r : R}
    (hr : r ∈ 𝒜 d) (n : ℕ) (a : 𝒜 n) (i : ℕ) (hi : s ^ i ∈ 𝒜 n) :
    awayMap 𝒜 hr (rfl : s * r = s * r)
      (HomogeneousLocalization.mk ⟨n, a, ⟨s ^ i, hi⟩, ⟨i, rfl⟩⟩) =
        HomogeneousLocalization.mk (𝒜 := 𝒜) (x := Submonoid.powers (s * r))
          ⟨n + i • d,
            ⟨(a : R) * r ^ i,
              SetLike.mul_mem_graded a.property (SetLike.pow_mem_graded i hr)⟩,
            ⟨(s * r) ^ i, by
              rw [mul_pow]
              exact SetLike.mul_mem_graded hi (SetLike.pow_mem_graded i hr)⟩,
            ⟨i, rfl⟩⟩ := by
  apply HomogeneousLocalization.val_injective
  exact val_awayMap_mk 𝒜 hr rfl n a i hi

private theorem naturality_mk {d : ℕ} (s r : R) (t v : S)
    (hs : f s = t) (hr : f r = v) (hdeg : r ∈ 𝒜 d)
    (n : ℕ) (a : 𝒜 n) (i : ℕ) (hi : s ^ i ∈ 𝒜 n) :
    mapAway 𝒜 ℬ f hf (s * r) (t * v) (by rw [map_mul, hs, hr])
        (awayMap 𝒜 hdeg (rfl : s * r = s * r)
          (HomogeneousLocalization.mk ⟨n, a, ⟨s ^ i, hi⟩, ⟨i, rfl⟩⟩)) =
      awayMap ℬ
        (show v ∈ ℬ d from by simpa only [hr] using! hf _ _ hdeg)
        (rfl : t * v = t * v)
        (mapAway 𝒜 ℬ f hf s t hs
          (HomogeneousLocalization.mk ⟨n, a, ⟨s ^ i, hi⟩, ⟨i, rfl⟩⟩)) := by
  rw [awayMap_mk_fraction, mapAway_mk, mapAway_mk, awayMap_mk_fraction]
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext (Submonoid.powers (t * v)) ?_ ?_ ?_
  · rfl
  · change f ((a : R) * r ^ i) = f a * v ^ i
    rw [map_mul, map_pow, hr]
  · rfl

/-- Homogeneous localization commutes with the actual product-chart transition. -/
theorem mapAway_comp_awayMap {d : ℕ} (s r : R) (t v : S)
    (hs : f s = t) (hr : f r = v) (hdeg : r ∈ 𝒜 d) :
    (mapAway 𝒜 ℬ f hf (s * r) (t * v) (by rw [map_mul, hs, hr])).comp
        (awayMap 𝒜 hdeg (rfl : s * r = s * r)) =
      (awayMap ℬ
        (show v ∈ ℬ d from by simpa only [hr] using! hf _ _ hdeg)
        (rfl : t * v = t * v)).comp (mapAway 𝒜 ℬ f hf s t hs) := by
  apply RingHom.ext
  intro x
  obtain ⟨⟨n, a, ⟨b, hb⟩, i, rfl : _ = b⟩, rfl⟩ :=
    HomogeneousLocalization.mk_surjective x
  exact naturality_mk 𝒜 ℬ f hf s r t v hs hr hdeg n a i hb

end VasiuICM.WeierstrassCubic.ScalingLocalizationCore

#print axioms VasiuICM.WeierstrassCubic.ScalingLocalizationCore.mapAway_comp_awayMap
