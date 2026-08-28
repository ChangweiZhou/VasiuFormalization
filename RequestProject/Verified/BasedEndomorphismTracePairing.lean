import RequestProject.Verified.MatrixTracePairing
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Trace pairing on endomorphisms of a finite free module

This file transports the perfect matrix trace pairing through a basis, then
identifies it literally with Mathlib's basis-independent `LinearMap.trace`.
It formalizes the ambient trace pairing in the first paragraph of Proposition
`prop:lie-recovery` of `Vasiu_integral_models_streamlined.tex`.
-/

universe uR uM uι

noncomputable section

variable {R : Type uR} {M : Type uM} {ι : Type uι} [CommRing R]
  [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

namespace Module.Basis

/-- **Matrix-coordinate equivalence for endomorphisms in Proposition
`prop:lie-recovery`.**  This is the linear part of Mathlib's canonical algebra
equivalence attached to the supplied basis. -/
noncomputable def endomorphismMatrixEquiv (b : Basis ι R M) :
    Module.End R M ≃ₗ[R] Matrix ι ι R :=
  (LinearMap.toMatrixAlgEquiv b).toLinearEquiv

/-- **Based perfect endomorphism trace pairing in Proposition
`prop:lie-recovery`.**  It is obtained by transporting the perfect matrix trace
pairing along `b`. -/
noncomputable def endomorphismTracePairingEquiv (b : Basis ι R M) :
    Module.End R M ≃ₗ[R] Module.Dual R (Module.End R M) :=
  b.endomorphismMatrixEquiv |>.trans
    ((matrixTracePairingEquiv R ι).trans b.endomorphismMatrixEquiv.dualMap)

/-- **Matrix evaluation formula for the based endomorphism trace pairing in
Proposition `prop:lie-recovery`.** -/
theorem basedEndomorphismTracePairingEquiv_apply (b : Basis ι R M)
    (X Y : Module.End R M) :
    b.endomorphismTracePairingEquiv X Y =
      Matrix.trace (b.endomorphismMatrixEquiv X * b.endomorphismMatrixEquiv Y) := by
  simp [endomorphismTracePairingEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply]

/-- **Symmetry of the based endomorphism trace pairing in Proposition
`prop:lie-recovery`.** -/
theorem basedEndomorphismTracePairingEquiv_symmetric (b : Basis ι R M)
    (X Y : Module.End R M) :
    b.endomorphismTracePairingEquiv X Y =
      b.endomorphismTracePairingEquiv Y X := by
  rw [basedEndomorphismTracePairingEquiv_apply, basedEndomorphismTracePairingEquiv_apply]
  exact Matrix.trace_mul_comm _ _

end Module.Basis

/-- **Canonical trace pairing on `End_R(M)` in Proposition
`prop:lie-recovery`.**  It sends `X` to `Y ↦ LinearMap.trace R M (X.comp Y)`;
no basis is stored in this definition. -/
noncomputable def endomorphismTracePairing :
    Module.End R M →ₗ[R] Module.Dual R (Module.End R M) where
  toFun X := (LinearMap.trace R M).comp (LinearMap.mulLeft R X)
  map_add' X Y := by
    ext Z
    simp [add_mul]
  map_smul' r X := by
    ext Z
    simp

/-- **Evaluation formula `τ_M(X)(Y) = Tr(XY)` for the trace pairing in
Proposition `prop:lie-recovery`.** -/
@[simp] theorem endomorphismTracePairing_apply (X Y : Module.End R M) :
    endomorphismTracePairing (R := R) (M := M) X Y =
      LinearMap.trace R M (X.comp Y) := rfl

/-- **Literal agreement between the canonical trace pairing and every
basis-transported matrix pairing in Proposition `prop:lie-recovery`.**  This
proves basis independence through Mathlib's canonical trace. -/
theorem endomorphismTracePairing_eq_based (b : Module.Basis ι R M) :
    endomorphismTracePairing (R := R) (M := M) =
      b.endomorphismTracePairingEquiv.toLinearMap := by
  ext X Y
  rw [endomorphismTracePairing_apply]
  change LinearMap.trace R M (X.comp Y) = b.endomorphismTracePairingEquiv X Y
  rw [Module.Basis.basedEndomorphismTracePairingEquiv_apply]
  rw [LinearMap.trace_eq_matrix_trace R b]
  exact congrArg Matrix.trace (LinearMap.toMatrixAlgEquiv_comp b X Y)

/-- **Symmetry `Tr(XY)=Tr(YX)` of the canonical endomorphism trace pairing in
Proposition `prop:lie-recovery`.** -/
theorem endomorphismTracePairing_symmetric (X Y : Module.End R M) :
    endomorphismTracePairing (R := R) (M := M) X Y =
      endomorphismTracePairing (R := R) (M := M) Y X := by
  exact LinearMap.trace_mul_comm R X Y

variable [Module.Free R M] [Module.Finite R M]

/-- **Basis-independent perfect trace pairing on `End_R(M)` in Proposition
`prop:lie-recovery`.**  Its linear map is the canonical map defined by
`LinearMap.trace`; a finite basis is used only to prove bijectivity. -/
noncomputable def endomorphismTracePairingEquiv :
    Module.End R M ≃ₗ[R] Module.Dual R (Module.End R M) :=
  LinearEquiv.ofBijective (endomorphismTracePairing (R := R) (M := M)) (by
    let b := Module.Free.chooseBasis R M
    letI : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
    rw [endomorphismTracePairing_eq_based (R := R) (M := M) b]
    exact b.endomorphismTracePairingEquiv.bijective)

/-- **Evaluation of the basis-independent perfect trace pairing from
Proposition `prop:lie-recovery`.** -/
@[simp] theorem endomorphismTracePairingEquiv_apply (X Y : Module.End R M) :
    endomorphismTracePairingEquiv (R := R) (M := M) X Y =
      LinearMap.trace R M (X.comp Y) := rfl

/-- **Symmetry of the basis-independent perfect trace pairing from Proposition
`prop:lie-recovery`.** -/
theorem endomorphismTracePairingEquiv_symmetric (X Y : Module.End R M) :
    endomorphismTracePairingEquiv (R := R) (M := M) X Y =
      endomorphismTracePairingEquiv (R := R) (M := M) Y X := by
  exact endomorphismTracePairing_symmetric X Y
