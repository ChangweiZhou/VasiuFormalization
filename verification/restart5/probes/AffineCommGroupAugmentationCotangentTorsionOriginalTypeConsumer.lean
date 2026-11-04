import RequestProject.Reuse.AffineCommGroupAugmentationCotangentTorsion
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace VasiuICM
example :
  ∀ (R : Type*) [CommRing R]
    (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsAffine G.carrier]
    (m : ℕ), G.mulByN m = G.hom ≫ G.one →
    let H := Γ(G.carrier, ⊤)
    let ι : Spec H ⟶ G.carrier := G.carrier.isoSpec.inv
    letI : Algebra R H := (Spec.preimage (ι ≫ G.hom)).hom.toAlgebra
    let hιg : ι ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R H)) :=
      (Spec.map_preimage (ι ≫ G.hom)).symm
    let hιe : Set.range G.toAnthropicRelativeGroupLaw.kwUnitSection.base ⊆ Set.range ι.base := by
      intro x hx
      exact ι.homeomorph.surjective x
    let ε := GoodReductionJacobian.RelativeGroupLaw.kwAug
      G.toAnthropicRelativeGroupLaw H ι hιg hιe
    ∀ ω : (RingHom.ker ε.toRingHom).Cotangent, m • ω = 0 :=
  affineCommGroup_augmentationCotangent_nsmul_eq_zero
end VasiuICM
