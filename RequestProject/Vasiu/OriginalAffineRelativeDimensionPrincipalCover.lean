import RequestProject.Vasiu.OriginalAffineAtlasSmooth
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.Smooth.NoetherianDescent

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original relative-dimension-one hypothesis produces a finite principal
cover by genuinely standard-smooth relative-dimension-one affine algebras.
Plain smoothness alone is not used to infer the dimension. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem affineAtlas_sections_locally_standardSmooth_relOne
    [SmoothOfRelativeDimension 1 A.hom] (U : A.carrier.affineOpens) :
    letI := A.hom.sectionsAlgebra U.1
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R Γ(A.carrier,U.1)) := by
  letI := A.hom.sectionsAlgebra U.1
  change RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
    (((Scheme.ΓSpecIso (.of R)).inv ≫ A.hom.appLE ⊤ U.1 (by simp)).hom)
  rw [CommRingCat.hom_comp,
    (RingHom.locally_respectsIso
      (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1))).cancel_left_isIso]
  exact HasRingHomProperty.appLE (@SmoothOfRelativeDimension 1) A.hom inferInstance
    ⟨⊤,isAffineOpen_top _⟩ U (by simp)

theorem affineAtlas_finite_standardSmooth_relOne_principal_cover
    [SmoothOfRelativeDimension 1 A.hom] (U : A.carrier.affineOpens) :
    letI := A.hom.sectionsAlgebra U.1
    ∃ s : Finset Γ(A.carrier,U.1), Ideal.span (s : Set Γ(A.carrier,U.1)) = ⊤ ∧
      ∀ t ∈ s, Algebra.IsStandardSmoothOfRelativeDimension 1 R (Localization.Away t) := by
  letI := A.hom.sectionsAlgebra U.1
  obtain ⟨s,hs,ht⟩ :=
    (RingHom.locally_iff_finite (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R Γ(A.carrier,U.1))).mp
      (A.affineAtlas_sections_locally_standardSmooth_relOne U)
  refine ⟨s,hs,?_⟩
  intro t hts
  have hh := ht t hts
  rw [← IsScalarTower.algebraMap_eq R Γ(A.carrier,U.1) (Localization.Away t)] at hh
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mp hh

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineAtlas_sections_locally_standardSmooth_relOne
#print axioms VasiuICM.AbelianSchemeCore.affineAtlas_finite_standardSmooth_relOne_principal_cover
