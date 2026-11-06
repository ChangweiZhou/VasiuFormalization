import RequestProject.Reuse.AnthropicRelativeGroupLawSquareZero
import Mathlib.RingTheory.Smooth.Kaehler

-- UNCOMPILED: actual canonical quotient-point diagrams; no new thickening definition.
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace GoodReductionJacobian.RelativeGroupLaw
universe u

theorem augmentationSquareZeroPoint_diagrams :
  ∀ (R : Type u) [CommRing R] (G : Scheme.{u})
    (g : G ⟶ Spec (CommRingCat.of R)) (LG : RelativeGroupLaw R g)
    (H : CommRingCat.{u}) [Algebra R H]
    (ι : Spec H ⟶ G) [IsOpenImmersion ι]
    (hιg : ι ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R H)))
    (hιe : Set.range LG.kwUnitSection.base ⊆ Set.range ι.base),
    let ε := kwAug LG H ι hιg hιe
    let C := H ⧸ (RingHom.ker ε.toRingHom)^2
    let q : H →ₐ[R] C := Ideal.Quotient.mkₐ R _
    let point := Spec.map (CommRingCat.ofHom q.toRingHom) ≫ ι
    point ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R C)) ∧
    Spec.map (CommRingCat.ofHom ε.kerSquareLift.toRingHom) ≫ point = LG.kwUnitSection := by
  intro R _ G g LG H _ ι _ hιg hιe ε C q point
  constructor
  · dsimp only [point]
    rw [Category.assoc, hιg, ← Spec.map_comp]
    congr 1
  · dsimp only [point]
    rw [← Category.assoc, ← Spec.map_comp]
    have hcomp : (CommRingCat.ofHom q.toRingHom) ≫
        (CommRingCat.ofHom ε.kerSquareLift.toRingHom) =
        CommRingCat.ofHom ε.toRingHom := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact ε.kerSquareLift_mk x
    rw [hcomp]
    exact kw_rglcktfm_map_aug LG H ι hιg hιe

end GoodReductionJacobian.RelativeGroupLaw
