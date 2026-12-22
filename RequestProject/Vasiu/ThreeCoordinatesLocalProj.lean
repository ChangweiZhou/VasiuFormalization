import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- One normalized coordinate puts one in the image of the irrelevant ideal.
The coefficient ring map is retained literally in eval₂Hom. -/
theorem threeCoordinates_map_irrelevant_eq_top
    {R C : Type u} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : Fin 3 → C) (j : Fin 3) (hj : a j = 1) :
    (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 3) R)).toIdeal.map
      (MvPolynomial.eval₂Hom ρ a) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have hx : (MvPolynomial.X j : MvPolynomial (Fin 3) R) ∈
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 3) R)).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ (show 0 < (1 : ℕ) by decide)
      (MvPolynomial.isHomogeneous_X R j)
  have h := Ideal.mem_map_of_mem (MvPolynomial.eval₂Hom ρ a) hx
  simpa only [MvPolynomial.eval₂Hom_X',hj] using! h

/-- The native Proj construction applied to three actual global functions on
a scheme chart, with one function equal to one. No gluing or embedding claim. -/
def threeCoordinatesToProj
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤)) (j : Fin 3) (hj : a j = 1) :
    X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) R) :=
  Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule (Fin 3) R)
    (MvPolynomial.eval₂Hom ρ a) (threeCoordinates_map_irrelevant_eq_top ρ a j hj)

theorem threeCoordinatesToProj_preimage_basicOpen
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤)) (j : Fin 3) (hj : a j = 1)
    (i : Fin 3) :
    threeCoordinatesToProj X ρ a j hj ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X i) =
        X.basicOpen (a i) := by
  simpa only [threeCoordinatesToProj,MvPolynomial.eval₂Hom_X'] using!
    Proj.fromOfGlobalSections_preimage_basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.eval₂Hom ρ a)
      (threeCoordinates_map_irrelevant_eq_top ρ a j hj)
      (show 0 < (1 : ℕ) by decide) (MvPolynomial.isHomogeneous_X R i)

theorem threeCoordinatesToProj_preimage_normalized
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤)) (j : Fin 3) (hj : a j = 1) :
    threeCoordinatesToProj X ρ a j hj ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j) = ⊤ := by
  rw [threeCoordinatesToProj_preimage_basicOpen,hj,Scheme.basicOpen_one]

/-- In the actual relative use, the coefficients are pulled back by p.appTop,
not by an unspecified algebra structure. This applies to p = U.ι ≫ A.hom. -/
def relativeThreeCoordinatesToProj {S X : Scheme.{u}} (p : X ⟶ S)
    (a : Fin 3 → Γ(X,⊤)) (j : Fin 3) (hj : a j = 1) :
    X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)) :=
  threeCoordinatesToProj X p.appTop.hom a j hj

@[simp] theorem relativeThreeCoordinates_eval_constant
    {S X : Scheme.{u}} (p : X ⟶ S) (a : Fin 3 → Γ(X,⊤)) (r : Γ(S,⊤)) :
    MvPolynomial.eval₂Hom p.appTop.hom a (MvPolynomial.C r) = p.appTop.hom r :=
  MvPolynomial.eval₂Hom_C _ _ _

end VasiuICM
#print axioms VasiuICM.relativeThreeCoordinatesToProj
#print axioms VasiuICM.threeCoordinatesToProj_preimage_basicOpen
