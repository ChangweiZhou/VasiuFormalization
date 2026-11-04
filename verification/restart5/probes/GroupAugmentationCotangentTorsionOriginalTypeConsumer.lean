import RequestProject.Reuse.GroupAugmentationCotangentTorsion
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace GoodReductionJacobian.RelativeGroupLaw
example :
  ∀ (R : Type*) [CommRing R] (G : Scheme)
    (g : G ⟶ Spec (CommRingCat.of R)) (LG : RelativeGroupLaw R g)
    (H : CommRingCat) [Algebra R H]
    (ι : Spec H ⟶ G) [IsOpenImmersion ι]
    (hιg : ι ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R H)))
    (hιe : Set.range LG.kwUnitSection.base ⊆ Set.range ι.base),
    let ε := kwAug LG H ι hιg hιe
    ∀ (m : ℕ), LG.schemeNsmul m = g ≫ LG.kwUnitSection →
      ∀ ω : (RingHom.ker ε.toRingHom).Cotangent, m • ω = 0 :=
  augmentationCotangent_nsmul_eq_zero_of_schemeNsmul_eq_zero
end GoodReductionJacobian.RelativeGroupLaw
