import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Projective chart restriction for a degree-zero denominator adjustment

The standard product-chart theorem is normalized to degree one here, with
abstract grading data. Concrete quotient gradings can then use its conclusion
without reducing the product-degree membership transport in the kernel.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.ScalingYChartRestrictionCore

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u
variable {R : Type u} [CommRing R]
variable {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem awayMap_awayι_of_degree_zero (s g t : R)
    (hs : s ∈ 𝒜 1) (hg : g ∈ 𝒜 0) (ht : t ∈ 𝒜 1) (h : t = s * g) :
    Spec.map (CommRingCat.ofHom (awayMap 𝒜 hg h)) ≫
        Proj.awayι 𝒜 s hs (by decide) =
      Proj.awayι 𝒜 t ht (by decide) :=
  Proj.SpecMap_awayMap_awayι 𝒜 hs (by decide) hg h

end VasiuICM.WeierstrassCubic.ScalingYChartRestrictionCore

#print axioms VasiuICM.WeierstrassCubic.ScalingYChartRestrictionCore.awayMap_awayι_of_degree_zero
