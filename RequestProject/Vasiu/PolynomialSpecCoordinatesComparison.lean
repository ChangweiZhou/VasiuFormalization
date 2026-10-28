import RequestProject.Vasiu.PolynomialSpecCoordinatesToProj

/-! Literal affine coordinate maps respect ring restriction and unit rescaling.
All section coordinates are transported by the actual ΓSpec isomorphism. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {R : Type u} [CommRing R]
variable {C D : Type (max u v)} [CommRing C] [CommRing D]

theorem polynomialSpecCoordinatesToProj_comp
    (ρ : R →+* C) (a : σ → C) (j : σ) (ha : IsUnit (a j)) (θ : C →+* D) :
    Spec.map (CommRingCat.ofHom θ) ≫ polynomialSpecCoordinatesToProj ρ a j ha =
      polynomialSpecCoordinatesToProj (θ.comp ρ) (fun i => θ (a i)) j (ha.map θ) := by
  unfold polynomialSpecCoordinatesToProj
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  exact congrArg CommRingCat.ofHom (polynomialCoordinateAwayEvaluation_comp ρ a j ha θ)

theorem polynomialSpecCoordinatesToProj_rescale
    (ρ : R →+* C) (a b : σ → C) (i j : σ) (hai : a i = 1) (hbj : b j = 1)
    (hbi : IsUnit (b i)) (c : C) (hba : ∀ k, b k = c * a k) :
    polynomialSpecCoordinatesToProj ρ a i (by rw [hai]; exact isUnit_one) =
      polynomialSpecCoordinatesToProj ρ b j (by rw [hbj]; exact isUnit_one) := by
  rw [polynomialSpecCoordinatesToProj_eq_native ρ a i hai,
    polynomialSpecCoordinatesToProj_eq_native ρ b j hbj]
  apply polynomialCoordinatesToProj_rescale _ _ _ _ _ _ i
    ((show IsUnit (a i) from by rw [hai]; exact isUnit_one).map
      (Scheme.ΓSpecIso (.of C)).inv.hom)
    (hbi.map (Scheme.ΓSpecIso (.of C)).inv.hom)
    ((Scheme.ΓSpecIso (.of C)).inv.hom c)
  intro k
  rw [hba k, map_mul]

end VasiuICM
#print axioms VasiuICM.polynomialSpecCoordinatesToProj_comp
#print axioms VasiuICM.polynomialSpecCoordinatesToProj_rescale
