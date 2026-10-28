import RequestProject.Vasiu.ProjectiveIdealLaurentQuotientRestriction
import RequestProject.Vasiu.PolynomialProjectiveOrderedGlobalRestriction

/-! Actual ordered sections of the original closed subscheme and their
literal quotient-Laurent restrictions. No finiteness assumption on global
sections and no reconstructed ideal are used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

private def ringEquivAddMap {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) : A →+ B := e.toAddMonoidHom

variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

abbrev projectiveIdealOrderedOpen {m : ℕ} (S : OrderedLaurentIndex N m) :=
  I.subschemeι ⁻¹ᵁ polynomialProjectiveOrderedOpen N R S

abbrev ProjectiveIdealCechTerm (q : ℕ) :=
  ∀ S : OrderedLaurentIndex N (q+1), Γ(I.subscheme,projectiveIdealOrderedOpen N R I S)

abbrev ProjectiveIdealQuotientCechTerm (q : ℕ) :=
  ∀ S : OrderedLaurentIndex N (q+1),
    ProjectiveIdealLaurentQuotient N R I (orderedLaurentCoordinateSet S)
      (orderedLaurentCoordinateSet_nonempty S)

def projectiveIdealCechDifferential {q : ℕ} (s : ProjectiveIdealCechTerm N R I q) :
    ProjectiveIdealCechTerm N R I (q+1) := fun S =>
  ∑ j : Fin (q+2), (-1 : ℤ)^j.val •
    (I.subscheme.presheaf.map (homOfLE (I.subschemeι.preimage_mono
      (Proj.basicOpen_mono _ _ _
        ⟨_,partialLaurentDenominator_factor R (orderedLaurentCoordinateSet_face_subset S j)⟩))).op).hom
      (s (orderedLaurentFace S j))

def projectiveIdealQuotientCechDifferential {q : ℕ}
    (s : ProjectiveIdealQuotientCechTerm N R I q) :
    ProjectiveIdealQuotientCechTerm N R I (q+1) := fun S =>
  ∑ j : Fin (q+2), (-1 : ℤ)^j.val •
    projectiveIdealLaurentQuotientRestriction R I
      (orderedLaurentCoordinateSet_face_subset S j)
      (orderedLaurentCoordinateSet_nonempty (orderedLaurentFace S j))
      (orderedLaurentCoordinateSet_nonempty S) (s (orderedLaurentFace S j))

def projectiveIdealCechQuotientEquiv (q : ℕ) :
    ProjectiveIdealCechTerm N R I q ≃+ ProjectiveIdealQuotientCechTerm N R I q :=
  AddEquiv.piCongrRight fun S =>
    (projectiveIdealLaurentQuotientSectionsEquiv N R I (orderedLaurentCoordinateSet S)
      (orderedLaurentCoordinateSet_nonempty S)).toAddEquiv

theorem projectiveIdealCechQuotientEquiv_differential {q : ℕ}
    (s : ProjectiveIdealCechTerm N R I q) :
    projectiveIdealCechQuotientEquiv N R I (q+1) (projectiveIdealCechDifferential N R I s) =
      projectiveIdealQuotientCechDifferential N R I (projectiveIdealCechQuotientEquiv N R I q s) := by
  funext S
  let e : Γ(I.subscheme,projectiveIdealOrderedOpen N R I S) →+
      ProjectiveIdealLaurentQuotient N R I (orderedLaurentCoordinateSet S)
        (orderedLaurentCoordinateSet_nonempty S) :=
    ringEquivAddMap (A := Γ(I.subscheme,projectiveIdealOrderedOpen N R I S))
      (B := ProjectiveIdealLaurentQuotient N R I (orderedLaurentCoordinateSet S)
        (orderedLaurentCoordinateSet_nonempty S))
      (projectiveIdealLaurentQuotientSectionsEquiv N R I (orderedLaurentCoordinateSet S)
        (orderedLaurentCoordinateSet_nonempty S))
  change e (∑ j : Fin (q+2), _) = ∑ j : Fin (q+2), _
  rw [map_sum e]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_zsmul e]
  congr 1
  exact projectiveIdealLaurentQuotientRestriction_sections R I
    (orderedLaurentCoordinateSet_face_subset S j)
    (orderedLaurentCoordinateSet_nonempty (orderedLaurentFace S j))
    (orderedLaurentCoordinateSet_nonempty S) (s (orderedLaurentFace S j))

end VasiuICM
#print axioms VasiuICM.projectiveIdealCechQuotientEquiv_differential
