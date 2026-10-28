import RequestProject.Vasiu.PolynomialCoordinateAwayEvaluation

/-! Naturality of the actual degree-zero coordinate evaluation under an
arbitrary coefficient-target ring homomorphism. -/
noncomputable section
universe u v w z
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w} {R : Type u} {C : Type v} {D : Type z}
variable [CommRing R] [CommRing C] [CommRing D]

theorem polynomialCoordinateAwayEvaluation_comp
    (ρ : R →+* C) (a : σ → C) (j : σ) (ha : IsUnit (a j)) (θ : C →+* D) :
    θ.comp (polynomialCoordinateAwayEvaluation ρ a j ha) =
      polynomialCoordinateAwayEvaluation (θ.comp ρ) (fun i => θ (a i)) j (ha.map θ) := by
  ext x
  obtain ⟨k,p,hp,rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.isHomogeneous_X R j) x
  apply ((ha.map θ).pow k).mul_left_cancel
  have hl := congrArg θ (polynomialCoordinateAwayEvaluation_mk_spec ρ a j ha k p hp)
  have hr := polynomialCoordinateAwayEvaluation_mk_spec
    (θ.comp ρ) (fun i => θ (a i)) j (ha.map θ) k p hp
  simp only [map_mul,map_pow,MvPolynomial.map_eval₂Hom] at hl
  exact hl.trans hr.symm

end VasiuICM
#print axioms VasiuICM.polynomialCoordinateAwayEvaluation_comp
