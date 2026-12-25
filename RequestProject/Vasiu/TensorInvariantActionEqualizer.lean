import RequestProject.Vasiu.FlatTensorAlgebraEqualizer
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Operations

/-! Native scalar-linear action on a base-changed algebra and the literal
finite orbit equalizer. No torsor or quotient assumption is made. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FiniteGroupQuotient
variable (R S A H : Type*) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Group H] [MulSemiringAction H A] [SMulCommClass H R A]

def tensorInvariantActionMap (h : H) : S ⊗[R] A →ₐ[S] S ⊗[R] A :=
  Algebra.TensorProduct.map (AlgHom.id S S) (MulSemiringAction.toAlgHom R A h)

theorem tensorInvariantActionMap_one :
    tensorInvariantActionMap R S A H 1 = AlgHom.id S _ := by
  ext s a
  simp [tensorInvariantActionMap]

theorem tensorInvariantActionMap_mul (h k : H) :
    tensorInvariantActionMap R S A H (h*k) =
      (tensorInvariantActionMap R S A H h).comp (tensorInvariantActionMap R S A H k) := by
  ext s a
  simp [tensorInvariantActionMap, mul_smul]

def tensorInvariantAction : MulSemiringAction H (S ⊗[R] A) where
  smul h x := tensorInvariantActionMap R S A H h x
  one_smul x := by
    change tensorInvariantActionMap R S A H 1 x = x
    rw [tensorInvariantActionMap_one]; rfl
  mul_smul h k x := by
    change tensorInvariantActionMap R S A H (h*k) x =
      tensorInvariantActionMap R S A H h (tensorInvariantActionMap R S A H k x)
    rw [tensorInvariantActionMap_mul]; rfl
  smul_zero h := map_zero _
  smul_add h := map_add _
  smul_one h := map_one _
  smul_mul h := map_mul _

local instance : MulSemiringAction H (S ⊗[R] A) := tensorInvariantAction R S A H
def tensorInvariantSMulCommClass : SMulCommClass H S (S ⊗[R] A) :=
  ⟨fun h s x => (tensorInvariantActionMap R S A H h).toLinearMap.map_smul s x⟩
local instance : SMulCommClass H S (S ⊗[R] A) := tensorInvariantSMulCommClass R S A H

def invariantOrbitMap : A →ₐ[R] (H → A) :=
  AlgHom.pi (R := R) (A := fun _ : H => A) (MulSemiringAction.toAlgHom R A)

theorem invariantSubalgebra_eq_equalizer :
    FixedPoints.subalgebra R A H =
      AlgHom.equalizer (invariantOrbitMap R A H) (Pi.constAlgHom R H A) := by
  ext a
  change (∀ h : H, h • a = a) ↔ (fun h : H => h • a) = (fun _ : H => a)
  exact ⟨funext, fun e h => congrFun e h⟩

variable [Fintype H] [DecidableEq H]

theorem tensorInvariantOrbitMap_piRight :
    (Algebra.TensorProduct.piRight R S S (fun _ : H => A)).toAlgHom.comp
      (tensorAlgebraMap R S (invariantOrbitMap R A H)) =
        invariantOrbitMap S (S ⊗[R] A) H := by
  ext s a h
  rfl

theorem tensorInvariantConstantMap_piRight :
    (Algebra.TensorProduct.piRight R S S (fun _ : H => A)).toAlgHom.comp
      (tensorAlgebraMap R S (Pi.constAlgHom R H A)) =
        Pi.constAlgHom S H (S ⊗[R] A) := by
  ext s a h
  rfl

theorem tensorInvariantEqualizer_eq :
    AlgHom.equalizer (tensorAlgebraMap R S (invariantOrbitMap R A H))
      (tensorAlgebraMap R S (Pi.constAlgHom R H A)) =
        FixedPoints.subalgebra S (S ⊗[R] A) H := by
  rw [invariantSubalgebra_eq_equalizer]
  rw [← tensorInvariantOrbitMap_piRight R S A H, ← tensorInvariantConstantMap_piRight R S A H]
  ext x
  exact (Algebra.TensorProduct.piRight R S S (fun _ : H => A)).injective.eq_iff.symm

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.tensorInvariantAction
#print axioms VasiuICM.FiniteGroupQuotient.tensorInvariantEqualizer_eq
