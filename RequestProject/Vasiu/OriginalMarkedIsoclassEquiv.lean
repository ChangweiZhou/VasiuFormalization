import RequestProject.Vasiu.OriginalMarkedIsoclassClassifier
import RequestProject.Vasiu.UniversalMarkedPullbackClassifier

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Fine affine classification of actual original marked-family isomorphism
classes. The inverse is the actual universal pullback, not a raw presentation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]

def universalPullbackFamily (phi : CoordinateRing R0 →ₐ[R0] T) : OriginalMarkedFamily T where
  family := universalMarkedPullbackObject R0 phi
  relativeDimension := inferInstance
  first := universalMarkedPullbackFirst R0 phi
  second := universalMarkedPullbackSecond R0 phi
  basis := universalMarkedPullback_isDrinfeldBasis R0 phi
  three_isUnit := universalMarkedPullback_three_isUnit R0 phi

theorem classifierAlgHom_universalPullback (phi : CoordinateRing R0 →ₐ[R0] T) :
    classifierAlgHom R0 (universalPullbackFamily R0 phi) = phi := by
  apply algHom_eq_of_spec_eq
  rw [classifierAlgHom_spec]
  exact universalMarkedPullback_classifier R0 phi

/-- An equivalence whose source remains the literal Type 1 quotient. -/
def isoclassEquiv : Isoclass T ≃ (CoordinateRing R0 →ₐ[R0] T) where
  toFun := isoclassClassifier R0
  invFun phi := (universalPullbackFamily R0 phi).toIsoclass
  left_inv q := by
    apply isoclassClassifier_injective R0
    exact classifierAlgHom_universalPullback R0 (isoclassClassifier R0 q)
  right_inv := classifierAlgHom_universalPullback R0

@[simp] theorem isoclassEquiv_mk (A : OriginalMarkedFamily T) :
    isoclassEquiv R0 A.toIsoclass = classifierAlgHom R0 A := rfl

@[simp] theorem isoclassEquiv_symm (phi : CoordinateRing R0 →ₐ[R0] T) :
    (isoclassEquiv R0).symm phi = (universalPullbackFamily R0 phi).toIsoclass := rfl

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierAlgHom_universalPullback
#print axioms VasiuICM.OriginalMarkedFamily.isoclassEquiv
#print axioms VasiuICM.OriginalMarkedFamily.isoclassEquiv_symm
