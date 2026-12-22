import RequestProject.Vasiu.LocallyStandardSmoothDimensionEtaleReflection
import RequestProject.Vasiu.StructuralAffineSectionsRelativeDimension
import RequestProject.Vasiu.AffineStructuralSectionMap
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Actual common-affine-chart dimension alignment. The structural scalars
are exactly p.sectionsAlgebra and (q≫p).sectionsAlgebra, and the intermediate
algebra map is the native q.appTop. A source point supplies nontriviality.
Only target STANDARD smoothness is explicit: this lemma does not assert that
the original quotient has yet been proved smooth. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
variable {R : Type} [CommRing R] {X Y : Scheme}

theorem affineEtale_standardTarget_relativeDimension
    (d : ℕ) (q : X ⟶ Y) (p : Y ⟶ Spec (.of R))
    [IsAffine X] [IsAffine Y] [Etale q] [SmoothOfRelativeDimension d (q ≫ p)]
    (x : X)
    (hstd : letI := p.sectionsAlgebra ⊤; Algebra.IsStandardSmooth R Γ(Y,⊤)) :
    letI := p.sectionsAlgebra ⊤
    Algebra.IsStandardSmoothOfRelativeDimension d R Γ(Y,⊤) := by
  letI := p.sectionsAlgebra ⊤
  letI := (q ≫ p).sectionsAlgebra ⊤
  let f := affineStructuralSectionMap (q ≫ p) p q rfl
  letI : Algebra Γ(Y,⊤) Γ(X,⊤) := f.toRingHom.toAlgebra
  letI : IsScalarTower R Γ(Y,⊤) Γ(X,⊤) := IsScalarTower.of_algHom f
  let z : PrimeSpectrum Γ(X,⊤) := X.isoSpec.hom x
  letI : Nontrivial Γ(Y,⊤) := (PrimeSpectrum.comap f.toRingHom z).nontrivial
  letI : Algebra.IsStandardSmooth R Γ(Y,⊤) := hstd
  letI : Algebra.Etale Γ(Y,⊤) Γ(X,⊤) := by
    change q.appTop.hom.Etale
    have ht := q.etale_appLE (isAffineOpen_top Y) (isAffineOpen_top X) (by simp)
    have he : q.appLE ⊤ ⊤ (by simp) = q.appTop := q.appLE_eq_app
    rwa [he] at ht
  exact standardSmooth_relativeDimension_of_locally_formallyEtale
    R Γ(Y,⊤) Γ(X,⊤) d z
    (structural_affine_sections_locally_standardSmooth_relativeDimension
      d (q ≫ p) ⊤ (isAffineOpen_top X))

#print axioms affineEtale_standardTarget_relativeDimension
end VasiuICM
