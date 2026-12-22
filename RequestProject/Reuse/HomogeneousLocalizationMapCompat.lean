/-
Compatibility for the Mathlib v4.31.0 upgrade (2026-12-22).

Mathlib v4.28.0 had `HomogeneousLocalization.map 𝒜 ℬ g comap_le hg` with a plain ring hom `g`
and a degree-preservation proof `hg`; Mathlib v4.31.0 takes a bundled `GradedRingHom` instead.
`HomogeneousLocalization.mapV428` keeps the v4.28.0 signature and is defined through the new map.
-/
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

namespace HomogeneousLocalization

variable {ι A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [AddCommMonoid ι] [DecidableEq ι] (𝒜 : ι → σ) [GradedRing 𝒜]
  {B τ : Type*} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  (ℬ : ι → τ) [GradedRing ℬ] {P : Submonoid A} {Q : Submonoid B}

/-- The v4.28.0 form of `HomogeneousLocalization.map`. -/
abbrev mapV428 (g : A →+* B) (comap_le : P ≤ Q.comap g) (hg : ∀ i, ∀ a ∈ 𝒜 i, g a ∈ ℬ i) :
    HomogeneousLocalization 𝒜 P →+* HomogeneousLocalization ℬ Q :=
  map ({ g with map_mem := fun {i x} hx => hg i x hx } : 𝒜 →+*ᵍ ℬ) comap_le

end HomogeneousLocalization
