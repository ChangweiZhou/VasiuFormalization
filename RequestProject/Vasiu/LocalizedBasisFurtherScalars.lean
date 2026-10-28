-- Extend a localized basis to ANY coefficient
-- algebra in which its denominator is a unit. This permits one product-basic
-- neighborhood for two quotients without iterated-family comparison choices.
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower

noncomputable section
universe u v
open scoped TensorProduct
namespace VasiuICM

/-- The original R-action on D is retained. The localization action is the
unique lift of that map, and its scalar tower is proved by lift_eq. -/
def basisTensorOfAwayBasis
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (D : Type u) [CommRing D] [Algebra R D]
    (hr : IsUnit (algebraMap R D r)) {κ : Type v}
    (b : Module.Basis κ (Localization.Away r) (LocalizedModule (.powers r) M)) :
    Module.Basis κ D (D ⊗[R] M) := by
  let L := Localization.Away r
  let f : L →+* D := IsLocalization.Away.lift r hr
  letI : Algebra L D := f.toAlgebra
  letI : IsScalarTower R L D := IsScalarTower.of_algebraMap_eq (by
    intro a
    exact (IsLocalization.Away.lift_eq r hr a).symm)
  let bt : Module.Basis κ L (L ⊗[R] M) :=
    b.map (LocalizedModule.equivTensorProduct (.powers r) M)
  exact (bt.baseChange D).map (TensorProduct.AlgebraTensorModule.cancelBaseChange R L D D M)

end VasiuICM
#print axioms VasiuICM.basisTensorOfAwayBasis
