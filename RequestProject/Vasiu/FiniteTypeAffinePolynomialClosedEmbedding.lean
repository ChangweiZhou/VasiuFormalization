import Mathlib.RingTheory.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! An actual finite-type affine algebra gives a literal closed embedding
in a finite-variable affine polynomial scheme over the SAME coefficient
ring. The finite variable type remains in the original universe. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable (D B : Type u) [CommRing D] [CommRing B] [Algebra D B]

theorem finiteType_exists_polynomial_closedEmbedding [Algebra.FiniteType D B] :
    ∃ (ι : Type u) (_ : Fintype ι) (φ : MvPolynomial ι D →ₐ[D] B),
      Function.Surjective φ ∧
      IsClosedImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) ∧
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap D (MvPolynomial ι D))) =
          Spec.map (CommRingCat.ofHom (algebraMap D B)) := by
  obtain ⟨ι,hι,φ,hφ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial').mp
    (inferInstance : Algebra.FiniteType D B)
  refine ⟨ι,hι,φ,hφ,IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom φ.toRingHom) hφ,?_⟩
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact φ.comp_algebraMap

end VasiuICM
#print axioms VasiuICM.finiteType_exists_polynomial_closedEmbedding
