import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldPoints

/-! # Base change of the original prescribed Drinfeld marking -/
set_option autoImplicit false
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* B) (n : ℕ)

local instance coefficientBaseMarking_separated {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

/-- The original lower basis pulled back to the coefficient-changed curve. -/
def coefficientDrinfeldBaseMarking
    (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := A) n A) :
    (projectiveCommGroupScheme (W.map f)).DrinfeldPoints (R := B) n B := by
  letI : Algebra A B := ((algebraMap B B).comp f).toAlgebra
  exact (coefficientDrinfeldPointsEquiv W f n B).symm
    ((projectiveCommGroupScheme W).drinfeldPointMap (R := A) n (Algebra.ofId A B) b)

theorem coefficientDrinfeldBaseMarking_equiv
    (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := A) n A) :
    letI : Algebra A B := ((algebraMap B B).comp f).toAlgebra
    coefficientDrinfeldPointsEquiv W f n B (coefficientDrinfeldBaseMarking W f n b) =
      (projectiveCommGroupScheme W).drinfeldPointMap (R := A) n (Algebra.ofId A B) b := by
  letI : Algebra A B := ((algebraMap B B).comp f).toAlgebra
  exact Equiv.apply_symm_apply _ _

end VasiuICM.WeierstrassCubic
