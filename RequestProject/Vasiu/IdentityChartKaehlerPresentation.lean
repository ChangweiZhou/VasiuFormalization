import RequestProject.Vasiu.IdentityChartAugmentation
import RequestProject.Vasiu.KaehlerCoefficientChange
import RequestProject.Reuse.AnthropicKaehlerAffineSections
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-! # The original differential sheaf on actual affine identity charts

The coefficient structure maps are the original scheme maps on sections.
The affine base open is formally unramified over the original coefficient
ring. Changing coefficients and using the established affine sheafification
comparison identifies its relative ring differentials with the sections of
the original differential sheaf.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace VasiuICM.IdentityChart

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of R))
  (U : X.affineOpens) (V : (Spec (CommRingCat.of R)).affineOpens)
  (hUV : U.1 ≤ p ⁻¹ᵁ V.1)

theorem coefficientScalarTower :
    letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
    letI := p.sectionsAlgebra U.1
    letI := coefficientAlgebra p U V hUV
    IsScalarTower R Γ(Spec (CommRingCat.of R), V.1) Γ(X, U.1) := by
  letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
  letI := p.sectionsAlgebra U.1
  letI := coefficientAlgebra p U V hUV
  refine IsScalarTower.of_algebraMap_eq fun r => ?_
  change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ p.appLE ⊤ U.1 le_top).hom r =
    (p.appLE V.1 U.1 hUV).hom
      (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        Scheme.Hom.appLE (𝟙 (Spec (CommRingCat.of R))) ⊤ V.1 le_top).hom r)
  rw [← CommRingCat.comp_apply, Category.assoc, Scheme.Hom.appLE_comp_appLE,
    Category.comp_id]

theorem baseOpen_formallyUnramified :
    letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
    Algebra.FormallyUnramified R Γ(Spec (CommRingCat.of R), V.1) := by
  letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
  rw [← RingHom.formallyUnramified_algebraMap]
  change ((Scheme.Hom.appLE (𝟙 (Spec (CommRingCat.of R))) ⊤ V.1 le_top).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).FormallyUnramified
  exact RingHom.FormallyUnramified.comp
    (RingHom.FormallyUnramified.of_surjective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2)
    (Scheme.Hom.formallyUnramified_appLE (𝟙 (Spec (CommRingCat.of R)))
      (isAffineOpen_top _) V.2 le_top)

def coefficientDifferentialEquiv :
    letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
    letI := p.sectionsAlgebra U.1
    letI := coefficientAlgebra p U V hUV
    Ω[Γ(X, U.1)⁄R] ≃ₗ[Γ(X, U.1)]
      Ω[Γ(X, U.1)⁄Γ(Spec (CommRingCat.of R), V.1)] := by
  letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
  letI := p.sectionsAlgebra U.1
  letI := coefficientAlgebra p U V hUV
  letI := coefficientScalarTower p U V hUV
  letI := baseOpen_formallyUnramified V
  exact kaehlerCoefficientChangeEquiv R Γ(Spec (CommRingCat.of R), V.1) Γ(X, U.1)

def differentialSectionsEquiv :
    letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
    letI := p.sectionsAlgebra U.1
    letI := coefficientAlgebra p U V hUV
    Ω[Γ(X, U.1)⁄Γ(Spec (CommRingCat.of R), V.1)] ≃ₗ[Γ(X, U.1)]
      Γ(p.kaehler, U.1) := by
  letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
  letI := p.sectionsAlgebra U.1
  letI := coefficientAlgebra p U V hUV
  exact (coefficientDifferentialEquiv p U V hUV).symm.trans
    (LinearEquiv.ofBijective (p.kaehlerToSectionsₗ U.1)
      (p.kaehlerToSections_bijective_of_isAffineOpen U.2))

theorem differentialSectionsEquiv_D (c : Γ(X, U.1)) :
    letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
    letI := p.sectionsAlgebra U.1
    letI := coefficientAlgebra p U V hUV
    differentialSectionsEquiv p U V hUV
        (KaehlerDifferential.D Γ(Spec (CommRingCat.of R), V.1) Γ(X, U.1) c) =
      p.kaehlerToSections U.1 (KaehlerDifferential.D R Γ(X, U.1) c) := by
  letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
  letI := p.sectionsAlgebra U.1
  letI := coefficientAlgebra p U V hUV
  letI := coefficientScalarTower p U V hUV
  letI := baseOpen_formallyUnramified V
  change p.kaehlerToSections U.1
    ((kaehlerCoefficientChangeEquiv R Γ(Spec (CommRingCat.of R), V.1) Γ(X, U.1)).symm
      (KaehlerDifferential.D Γ(Spec (CommRingCat.of R), V.1) Γ(X, U.1) c)) = _
  rw [kaehlerCoefficientChangeEquiv_symm_D]

end VasiuICM.IdentityChart

#print axioms VasiuICM.IdentityChart.baseOpen_formallyUnramified
#print axioms VasiuICM.IdentityChart.differentialSectionsEquiv
#print axioms VasiuICM.IdentityChart.differentialSectionsEquiv_D
