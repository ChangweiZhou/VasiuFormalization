import RequestProject.Vasiu.HomogeneousAwayCoordinateRescaling
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A coordinate tuple with invertible j-coordinate defines a literal map
into the j-th affine chart of native Proj, via its degree-zero ring. -/
def homogeneousCoordinatesToBasicOpen
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤))
    (j : Fin 3) (ha : IsUnit (a j)) :
    X ⟶ (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.X j)).toScheme :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (homogeneousCoordinateAwayEvaluation ρ a j ha)) ≫
    (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X R j) (show 0 < (1 : ℕ) by decide)).inv

/-- The corresponding explicit chart-factorized morphism to Proj.
Comparison with Proj.fromOfGlobalSections is a separate bridge. -/
def homogeneousCoordinatesToProjViaChart
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤))
    (j : Fin 3) (ha : IsUnit (a j)) :
    X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) R) :=
  homogeneousCoordinatesToBasicOpen X ρ a j ha ≫
    (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).ι

@[simp] theorem homogeneousCoordinatesToProjViaChart_factorization
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤))
    (j : Fin 3) (ha : IsUnit (a j)) :
    homogeneousCoordinatesToBasicOpen X ρ a j ha ≫
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).ι =
        homogeneousCoordinatesToProjViaChart X ρ a j ha := rfl

/-- Checked equality of the actual degree-zero evaluation ring homs gives
equality of the actual scheme maps into the COMMON affine chart. -/
theorem homogeneousCoordinatesToBasicOpen_rescale
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a b : Fin 3 → Γ(X,⊤))
    (j : Fin 3) (ha : IsUnit (a j)) (hb : IsUnit (b j))
    (c : Γ(X,⊤)) (hba : ∀ i, b i = c * a i) :
    homogeneousCoordinatesToBasicOpen X ρ a j ha =
      homogeneousCoordinatesToBasicOpen X ρ b j hb := by
  unfold homogeneousCoordinatesToBasicOpen
  rw [homogeneousCoordinateAwayEvaluation_rescale ρ a b j ha hb c hba]

/-- Rescaling equality after inclusion of that same chart into Proj. -/
theorem homogeneousCoordinatesToProjViaChart_rescale
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a b : Fin 3 → Γ(X,⊤))
    (j : Fin 3) (ha : IsUnit (a j)) (hb : IsUnit (b j))
    (c : Γ(X,⊤)) (hba : ∀ i, b i = c * a i) :
    homogeneousCoordinatesToProjViaChart X ρ a j ha =
      homogeneousCoordinatesToProjViaChart X ρ b j hb := by
  unfold homogeneousCoordinatesToProjViaChart
  rw [homogeneousCoordinatesToBasicOpen_rescale X ρ a b j ha hb c hba]

end VasiuICM
#print axioms VasiuICM.homogeneousCoordinatesToProjViaChart_rescale
