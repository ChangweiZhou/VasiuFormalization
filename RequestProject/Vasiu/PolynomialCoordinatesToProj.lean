import RequestProject.Vasiu.PolynomialCoordinateAwayEvaluation
import RequestProject.Vasiu.ProjFromGlobalSectionsUnitChart

/-! Actual arbitrary-coordinate native Proj maps, their exact affine-chart
factorization, and unit rescaling invariance for later Segre chart gluing. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {R : Type u} [CommRing R]

theorem polynomialCoordinates_irrelevant_eq_top {C : Type (max u v)} [CommRing C]
    (ρ : R →+* C) (a : σ → C) (j : σ) (hj : a j = 1) :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ R)).toIdeal.map
      (MvPolynomial.eval₂Hom ρ a) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have hx : (MvPolynomial.X j : MvPolynomial σ R) ∈
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ R)).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ (show 0 < (1:ℕ) by decide)
      (MvPolynomial.isHomogeneous_X R j)
  have h := Ideal.mem_map_of_mem (MvPolynomial.eval₂Hom ρ a) hx
  simpa only [MvPolynomial.eval₂Hom_X',hj] using! h

def polynomialCoordinatesToProj (X : Scheme.{max u v})
    (ρ : R →+* Γ(X,⊤)) (a : σ → Γ(X,⊤))
    (hf : (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ R)).toIdeal.map
      (MvPolynomial.eval₂Hom ρ a) = ⊤) :
    X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ R) :=
  Proj.fromOfGlobalSections _ (MvPolynomial.eval₂Hom ρ a) hf

theorem polynomialCoordinatesToProj_preimage (X : Scheme.{max u v})
    (ρ : R →+* Γ(X,⊤)) (a : σ → Γ(X,⊤)) (hf) (i : σ) :
    polynomialCoordinatesToProj X ρ a hf ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) =
        X.basicOpen (a i) := by
  simpa only [polynomialCoordinatesToProj,MvPolynomial.eval₂Hom_X'] using!
    Proj.fromOfGlobalSections_preimage_basicOpen
      (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.eval₂Hom ρ a) hf
      (show 0 < (1:ℕ) by decide) (MvPolynomial.isHomogeneous_X R i)

theorem polynomialCoordinatesToProj_unit_chart (X : Scheme.{max u v})
    (ρ : R →+* Γ(X,⊤)) (a : σ → Γ(X,⊤)) (hf) (j : σ) (ha : IsUnit (a j)) :
    polynomialCoordinatesToProj X ρ a hf =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (polynomialCoordinateAwayEvaluation ρ a j ha)) ≫
        (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule σ R)
          (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X R j)
          (show 0 < (1:ℕ) by decide)).inv ≫
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X j)).ι := by
  simpa only [polynomialCoordinatesToProj,polynomialCoordinateAwayEvaluation,Category.assoc] using!
    proj_fromOfGlobalSections_of_isUnit
      (MvPolynomial.homogeneousSubmodule σ R) X (MvPolynomial.eval₂Hom ρ a) hf
      (MvPolynomial.X j) (show 0 < (1:ℕ) by decide) (MvPolynomial.isHomogeneous_X R j)
      (by simpa only [MvPolynomial.eval₂Hom_X'] using! ha)

theorem polynomialCoordinatesToProj_rescale (X : Scheme.{max u v})
    (ρ : R →+* Γ(X,⊤)) (a b : σ → Γ(X,⊤)) (ha) (hb)
    (j : σ) (haj : IsUnit (a j)) (hbj : IsUnit (b j))
    (c : Γ(X,⊤)) (hba : ∀ i, b i = c * a i) :
    polynomialCoordinatesToProj X ρ a ha = polynomialCoordinatesToProj X ρ b hb := by
  rw [polynomialCoordinatesToProj_unit_chart X ρ a ha j haj,
    polynomialCoordinatesToProj_unit_chart X ρ b hb j hbj,
    polynomialCoordinateAwayEvaluation_rescale ρ a b j haj hbj c hba]

end VasiuICM
#print axioms VasiuICM.polynomialCoordinatesToProj_preimage
#print axioms VasiuICM.polynomialCoordinatesToProj_unit_chart
#print axioms VasiuICM.polynomialCoordinatesToProj_rescale
