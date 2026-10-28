import RequestProject.Vasiu.PolynomialCoordinatesToProj
import RequestProject.Vasiu.PolynomialCoordinateEvaluationNaturality

/-! The literal affine chart map from ring coordinates agrees with the
native global-section Proj construction under the ACTUAL ΓSpec isomorphism. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {R : Type u} [CommRing R]
variable {C : Type (max u v)} [CommRing C]

def polynomialSpecCoordinatesToProj (ρ : R →+* C) (a : σ → C) (j : σ) (ha : IsUnit (a j)) :
    Spec (.of C) ⟶ Proj (MvPolynomial.homogeneousSubmodule σ R) :=
  Spec.map (CommRingCat.ofHom (polynomialCoordinateAwayEvaluation ρ a j ha)) ≫
    Proj.awayι _ _ (MvPolynomial.isHomogeneous_X R j) one_pos

theorem polynomialSpecCoordinatesToProj_eq_native
    (ρ : R →+* C) (a : σ → C) (j : σ) (hj : a j = 1) :
    polynomialSpecCoordinatesToProj ρ a j (show IsUnit (a j) from by rw [hj]; exact isUnit_one) =
      polynomialCoordinatesToProj (Spec (.of C))
        ((Scheme.ΓSpecIso (.of C)).inv.hom.comp ρ)
        (fun i => (Scheme.ΓSpecIso (.of C)).inv.hom (a i))
        (polynomialCoordinates_irrelevant_eq_top _ _ j (by rw [hj,map_one])) := by
  let θ := (Scheme.ΓSpecIso (.of C)).inv.hom
  rw [polynomialCoordinatesToProj_unit_chart _ _ _ _ j
    (show IsUnit (θ (a j)) from (show IsUnit (a j) from by rw [hj]; exact isUnit_one).map θ)]
  rw [← polynomialCoordinateAwayEvaluation_comp ρ a j (show IsUnit (a j) from by rw [hj]; exact isUnit_one) θ]
  simp only [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  have hθ : (Spec (.of C)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom θ) = 𝟙 _ := by
    change (Spec (.of C)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of C)).inv = 𝟙 _
    exact toSpecΓ_SpecMap_ΓSpecIso_inv (.of C)
  rw [← Category.assoc (Spec (.of C)).toSpecΓ, hθ, Category.id_comp]
  rfl

end VasiuICM
#print axioms VasiuICM.polynomialSpecCoordinatesToProj_eq_native
