import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldBasis
import RequestProject.Vasiu.IntrinsicDrinfeldBasisTestNaturality
import RequestProject.Vasiu.WeierstrassCubicProper

/-! Canonical lifts of the ORIGINAL marked sections to the literal
coefficient-changed elliptic cubic. Full graph basis is produced by actual
test pullback and coefficient-cartesian transport, with no field, flatness,
Noetherian, or supplied new-basis premise. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)

def cyclicCoefficientSection :
    SchemeHomOver (𝟙 (Spec (.of S))) (projectiveCommGroupScheme (W.map f)).hom :=
  coefficientSectionLift W f (𝟙 _) (GoodReductionJacobian.schemeHomOverComp
    (Spec.map (CommRingCat.ofHom f)) (by simp only [Category.comp_id,Category.id_comp]) P)

@[reassoc] theorem cyclicCoefficientSection_coefficientMap :
    (cyclicCoefficientSection W f P).val ≫ projectiveCoefficientMap W f =
      Spec.map (CommRingCat.ofHom f) ≫ P.val := by
  exact coefficientSectionLift_coefficientMap W f (𝟙 _) _

theorem cyclicCoefficientSection_basis (n : ℕ)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q) :
    (projectiveCommGroupScheme (W.map f)).IsDrinfeldBasisOver n (𝟙 _)
      (cyclicCoefficientSection W f P) (cyclicCoefficientSection W f Q) := by
  letI : IsSeparated (projectiveCommGroupScheme W).hom := by
    letI : IsProper (structureMorphism W) := structureMorphism_isProper W
    change IsSeparated (structureMorphism W)
    infer_instance
  apply (isDrinfeldBasisOver_projectiveCoefficient_iff W f (𝟙 _) n _ _).mpr
  dsimp only [cyclicCoefficientSection]
  rw [coefficientSectionOver_sectionLift,coefficientSectionOver_sectionLift]
  exact hb.test_natural (projectiveCommGroupScheme W) (𝟙 _)
    ((𝟙 _) ≫ Spec.map (CommRingCat.ofHom f))
    (Spec.map (CommRingCat.ofHom f))
    (by simp only [Category.comp_id,Category.id_comp]) n P Q

#print axioms cyclicCoefficientSection
#print axioms cyclicCoefficientSection_coefficientMap
#print axioms cyclicCoefficientSection_basis
end VasiuICM.WeierstrassCubic
