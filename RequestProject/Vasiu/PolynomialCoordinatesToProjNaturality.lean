import RequestProject.Vasiu.PolynomialCoordinatesToProj
import RequestProject.Vasiu.ProjGlobalSectionsNaturality

/-! Literal source-morphism naturality for arbitrary coordinate tuples,
retaining the actual coefficient and section restriction maps. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type v} {R : Type u} [CommRing R]

theorem polynomialCoordinatesToProj_naturality
    {X Y : Scheme.{max u v}} (h : Y ⟶ X)
    (ρ : R →+* Γ(X,⊤)) (ρ' : R →+* Γ(Y,⊤))
    (a : σ → Γ(X,⊤)) (b : σ → Γ(Y,⊤)) (ha) (hb)
    (hρ : h.appTop.hom.comp ρ = ρ')
    (hab : ∀ i, h.appTop (a i) = b i) :
    h ≫ polynomialCoordinatesToProj X ρ a ha = polynomialCoordinatesToProj Y ρ' b hb := by
  have he : h.appTop.hom.comp (MvPolynomial.eval₂Hom ρ a) =
      MvPolynomial.eval₂Hom ρ' b := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simpa only [RingHom.comp_apply,MvPolynomial.eval₂Hom_C] using! RingHom.congr_fun hρ r
    · intro i
      simpa only [RingHom.comp_apply,MvPolynomial.eval₂Hom_X'] using! hab i
  have hn := Proj.fromOfGlobalSections_naturality
    (MvPolynomial.homogeneousSubmodule σ R) h (MvPolynomial.eval₂Hom ρ a) ha
    (Proj.map_irrelevant_comp_appTop_eq_top
      (MvPolynomial.homogeneousSubmodule σ R) h (MvPolynomial.eval₂Hom ρ a) ha)
  simpa only [polynomialCoordinatesToProj,he] using! hn

end VasiuICM
#print axioms VasiuICM.polynomialCoordinatesToProj_naturality
