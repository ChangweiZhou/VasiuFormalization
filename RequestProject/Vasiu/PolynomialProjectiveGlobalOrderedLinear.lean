import RequestProject.Vasiu.PolynomialProjectiveOrderedGlobalRestriction
import RequestProject.Vasiu.PolynomialProjectiveOverlapStructuralScalar
import RequestProject.Vasiu.OrderedLaurentWeightDifferentialLinear

/-! Actual global sections map R-linearly to the finite ordered Laurent
weight-zero terms. The source action is literally ΓSpecIso.inv then the
original structural p.appLE, with checked overlap scalar readback. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]

def polynomialProjectiveGlobalConstants : R →+* Γ(PolynomialProjectiveScheme N R,⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ (polynomialProjectiveStructure N R).appLE ⊤ ⊤ (by simp)).hom

def polynomialProjectiveGlobalAlgebra : Algebra R Γ(PolynomialProjectiveScheme N R,⊤) :=
  (polynomialProjectiveGlobalConstants N R).toAlgebra

theorem polynomialProjectiveGlobalConstants_restrict
    (J : Finset (Fin N)) (hJ : J.Nonempty) (r : R) :
    (PolynomialProjectiveScheme N R).presheaf.map
      (homOfLE (show Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R)
        (partialLaurentDenominator N J R) ≤ ⊤ from le_top)).op
          (polynomialProjectiveGlobalConstants N R r) = polynomialProjectiveOverlapConstants N J R r := by
  have h : CommRingCat.ofHom (polynomialProjectiveGlobalConstants N R) ≫
      (PolynomialProjectiveScheme N R).presheaf.map
        (homOfLE (show Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R)
          (partialLaurentDenominator N J R) ≤ ⊤ from le_top)).op =
      CommRingCat.ofHom (polynomialProjectiveOverlapConstants N J R) := by
    change ((Scheme.ΓSpecIso (.of R)).inv ≫ (polynomialProjectiveStructure N R).appLE ⊤ ⊤ _) ≫ _ = _
    rw [Category.assoc,Scheme.Hom.appLE_map]
    exact (polynomialProjectiveOverlap_constant_structure N J R hJ).symm
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) r

def polynomialProjectiveGlobalToOrderedWeightZero :
    letI := polynomialProjectiveGlobalAlgebra N R
    Γ(PolynomialProjectiveScheme N R,⊤) →ₗ[R] OrderedLaurentWeightTerm R N 1 0 := by
  letI := polynomialProjectiveGlobalAlgebra N R
  exact {
    toFun := fun z S => polynomialProjectiveOverlapLaurentEquiv N (orderedLaurentCoordinateSet S) R
      (orderedLaurentCoordinateSet_nonempty S) (polynomialProjectiveGlobalRestriction N R z S)
    map_add' := fun z w => by
      funext S
      simp only [polynomialProjectiveGlobalRestriction,map_add]
      rfl
    map_smul' := fun r z => by
      funext S
      let J := orderedLaurentCoordinateSet S
      letI := (polynomialProjectiveOverlapConstants N J R).toAlgebra
      let e := polynomialProjectiveOverlapLaurentAlgEquiv N J R (orderedLaurentCoordinateSet_nonempty S)
      change e ((PolynomialProjectiveScheme N R).presheaf.map
        (homOfLE (show Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R)
          (partialLaurentDenominator N J R) ≤ ⊤ from le_top)).op
            (polynomialProjectiveGlobalConstants N R r * z)) = r • e _
      rw [map_mul,polynomialProjectiveGlobalConstants_restrict N R J
        (orderedLaurentCoordinateSet_nonempty S)]
      exact map_smul e r _ }

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveGlobalConstants_restrict
#print axioms VasiuICM.polynomialProjectiveGlobalToOrderedWeightZero
