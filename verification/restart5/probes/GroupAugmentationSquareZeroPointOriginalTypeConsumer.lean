import RequestProject.Reuse.GroupAugmentationSquareZeroPoint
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
    let C := H ⧸ (RingHom.ker ε.toRingHom)^2
    let q : H →ₐ[R] C := Ideal.Quotient.mkₐ R _
    let point := Spec.map (CommRingCat.ofHom q.toRingHom) ≫ ι
    point ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R C)) ∧
    Spec.map (CommRingCat.ofHom ε.kerSquareLift.toRingHom) ≫ point = LG.kwUnitSection :=
  augmentationSquareZeroPoint_diagrams
end GoodReductionJacobian.RelativeGroupLaw
