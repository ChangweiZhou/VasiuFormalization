import RequestProject.Vasiu.NativeCubicCyclicCoefficientBasis

/-! Literal original modular labels under the canonical coefficient lift.
The equality is of actual scheme morphisms, including all nonreduced tests. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)

@[reassoc] theorem cyclicCoefficientSection_basisTuple (n : ℕ) (i : Fin (n*n)) :
    (projectiveCommGroupScheme (W.map f)).toAnthropicRelativeGroupLaw.basisTupleOver
      n (𝟙 _) (cyclicCoefficientSection W f P) (cyclicCoefficientSection W f Q) i ≫
      projectiveCoefficientMap W f =
    Spec.map (CommRingCat.ofHom f) ≫
      (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 _) P Q i := by
  letI : IsSeparated (projectiveCommGroupScheme W).hom := by
    letI : IsProper (structureMorphism W) := structureMorphism_isProper W
    change IsSeparated (structureMorphism W)
    infer_instance
  rw [basisTupleOver_coefficient]
  dsimp only [cyclicCoefficientSection]
  rw [coefficientSectionOver_sectionLift,coefficientSectionOver_sectionLift]
  exact ((projectiveCommGroupScheme W).basisTupleOver_test_natural (𝟙 _)
    ((𝟙 _) ≫ Spec.map (CommRingCat.ofHom f))
    (Spec.map (CommRingCat.ofHom f))
    (by simp only [Category.comp_id,Category.id_comp]) n P Q i).symm

#print axioms cyclicCoefficientSection_basisTuple
end VasiuICM.WeierstrassCubic
