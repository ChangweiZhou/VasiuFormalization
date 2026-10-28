import RequestProject.Vasiu.ProjectiveIdealPivotLaurentGenerators
import RequestProject.Vasiu.OrderedLaurentWeightDifferentialLinear
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Actual closed-subscheme sections on a nonempty projective coordinate
overlap are the quotient of the constructed weight-zero Laurent chart by
the original ideal sheaf's literal transported ideal. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

 theorem idealSubscheme_quotientEquiv_app {X : Scheme} (I : X.IdealSheafData)
    (U : X.affineOpens) {B : Type u} [CommRing B] (e : Γ(X,U.1) ≃+* B)
    (s : Γ(X,U.1)) :
    ((I.subschemeObjIso U).commRingCatIsoToRingEquiv.trans
      (Ideal.quotientEquiv (I.ideal U) ((I.ideal U).map e.toRingHom) e rfl)).toRingHom
        ((I.subschemeι.app U.1).hom s) =
      Ideal.Quotient.mk ((I.ideal U).map e.toRingHom) (e.toRingHom s) := by
  let q := (I.subschemeObjIso U).commRingCatIsoToRingEquiv
  have hs : (I.subschemeι.app U.1).hom s = q.symm (Ideal.Quotient.mk (I.ideal U) s) :=
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (I.subschemeι_app U)) s
  change Ideal.quotientEquiv _ _ e rfl (q ((I.subschemeι.app U.1).hom s)) = _
  rw [hs,q.apply_symm_apply]
  rfl

variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

abbrev projectiveLaurentAffineOpen (J : Finset (Fin N)) (hJ : J.Nonempty) :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).affineOpens :=
  ⟨Proj.basicOpen _ (partialLaurentDenominator N J R),Proj.isAffineOpen_basicOpen _ _
    (partialLaurentDenominator_homogeneous N J R) (Finset.card_pos.mpr hJ)⟩

abbrev ProjectiveIdealLaurentQuotient (J : Finset (Fin N)) (hJ : J.Nonempty) :=
  partialLaurentWeightComponent N J R 0 ⧸ projectiveIdealLaurentOverlap N J R I hJ

def projectiveIdealLaurentQuotientSectionsEquiv (J : Finset (Fin N)) (hJ : J.Nonempty) :
    Γ(I.subscheme,I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R J hJ).1) ≃+*
      ProjectiveIdealLaurentQuotient N R I J hJ :=
  (I.subschemeObjIso (projectiveLaurentAffineOpen N R J hJ)).commRingCatIsoToRingEquiv.trans
    (Ideal.quotientEquiv _ _ (polynomialProjectiveOverlapLaurentEquiv N J R hJ) rfl)

theorem projectiveIdealLaurentQuotientSectionsEquiv_app
    (J : Finset (Fin N)) (hJ : J.Nonempty)
    (s : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin N) R),
      (projectiveLaurentAffineOpen N R J hJ).1)) :
    (projectiveIdealLaurentQuotientSectionsEquiv N R I J hJ).toRingHom
      ((I.subschemeι.app (projectiveLaurentAffineOpen N R J hJ).1).hom s) =
      (Ideal.Quotient.mk (projectiveIdealLaurentOverlap N J R I hJ))
        ((polynomialProjectiveOverlapLaurentEquiv N J R hJ).toRingHom s) := by
  exact idealSubscheme_quotientEquiv_app I (projectiveLaurentAffineOpen N R J hJ)
    (polynomialProjectiveOverlapLaurentEquiv N J R hJ) s

end VasiuICM
#print axioms VasiuICM.projectiveIdealLaurentQuotientSectionsEquiv
#print axioms VasiuICM.projectiveIdealLaurentQuotientSectionsEquiv_app
