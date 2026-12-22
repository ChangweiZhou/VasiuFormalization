import RequestProject.Reuse.NormalTensorEnlargedHodge
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod

noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uS uC uL uT uP
variable (R : Type uR) [CommRing R]
  (C : Type uC) [AddCommGroup C] [Module R C]
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (e : ((l → R) × (t → R)) ≃ₗ[R] P)

/-- Tensor coordinates for an arbitrary coefficient module, without any flatness premise. -/
def normalCoefficientTensorEquiv : C ⊗[R] P ≃ₗ[R] ((l → C) × (t → C)) := by
  classical
  exact (e.symm.lTensor C).trans
    ((TensorProduct.prodRight R R C (l → R) (t → R)).trans
      ((TensorProduct.piScalarRight R R C l).prodCongr
        (TensorProduct.piScalarRight R R C t)))

theorem normalCoefficientTensorEquiv_tmul (c : C) (x : P) :
    normalCoefficientTensorEquiv R C l t P e (c ⊗ₜ[R] x) =
      (fun a => (e.symm x).1 a • c, fun b => (e.symm x).2 b • c) := by
  classical
  simp [normalCoefficientTensorEquiv]

variable (S : Type uS) [CommRing S] (f : R →+* S) (K : Ideal S)

/-- Literal ideal coefficient inclusion, with the native scalar action through f. -/
def idealCoefficientTensorInclusion :
    letI := Module.compHom S f;
    letI := Module.compHom K f;
    K ⊗[R] P →ₗ[R] S ⊗[R] P := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  let k : K →ₗ[R] S := {
    toFun := fun x => x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact k.rTensor P

theorem idealCoefficientTensorInclusion_tmul (k : K) (x : P) :
    letI := Module.compHom S f;
    letI := Module.compHom K f;
    idealCoefficientTensorInclusion R P S f K (k ⊗ₜ[R] x) = (k : S) ⊗ₜ[R] x := rfl

/-- Coordinatewise literal inclusion of the coefficient ideal. -/
def idealCoefficientCoordinatesInclusion :
    letI := Module.compHom S f;
    letI := Module.compHom K f;
    ((l → K) × (t → K)) →ₗ[R] ((l → S) × (t → S)) := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  exact {
    toFun := fun x => (fun a => (x.1 a : S), fun b => (x.2 b : S))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The arbitrary coefficient tensor coordinates commute with the existing native ambient coordinates. -/
theorem idealCoefficientTensor_coordinates :
    letI := Module.compHom S f;
    letI := Module.compHom K f;
    ∀ z : K ⊗[R] P,
      normalOriginalSourceBaseChange R S f l t P e
        (idealCoefficientTensorInclusion R P S f K z) =
      idealCoefficientCoordinatesInclusion R l t S f K
        (normalCoefficientTensorEquiv R K l t P e z) := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul k x =>
    rw [idealCoefficientTensorInclusion_tmul]
    change normalOriginalSourceBaseChange R S f l t P e
      (ringHomTensorTmul R S f P (k : S) x) = _
    rw [normalOriginalSourceBaseChange_tmul, normalCoefficientTensorEquiv_tmul]
    apply Prod.ext
    · funext a
      change (k : S) * f ((e.symm x).1 a) = f ((e.symm x).1 a) * (k : S)
      exact mul_comm _ _
    · funext b
      change (k : S) * f ((e.symm x).2 b) = f ((e.symm x).2 b) * (k : S)
      exact mul_comm _ _
  | add z w hz hw => simp only [map_add, hz, hw]

include e in
/-- The literal coefficient tensor inclusion is injective for the given finite free coordinates. -/
theorem idealCoefficientTensorInclusion_injective :
    letI := Module.compHom S f;
    letI := Module.compHom K f;
    Function.Injective (idealCoefficientTensorInclusion R P S f K) := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  intro x y hxy
  have he := congrArg (normalOriginalSourceBaseChange R S f l t P e) hxy
  rw [idealCoefficientTensor_coordinates R l t P e S f K x,
    idealCoefficientTensor_coordinates R l t P e S f K y] at he
  apply (normalCoefficientTensorEquiv R K l t P e).injective
  apply Prod.ext
  · funext a
    apply Subtype.ext
    exact congrArg (fun v : (l → S) × (t → S) => v.1 a) he
  · funext b
    apply Subtype.ext
    exact congrArg (fun v : (l → S) × (t → S) => v.2 b) he

variable (I : Ideal R) (J : Ideal S) (Q : Submodule R P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion R I l t))
  (hIJ : I ≤ Ideal.comap f J)

include hQ hIJ in
/-- Exact relative Hodge coordinate condition; only the second block meets the target ideal. -/
theorem idealCoefficientTensor_hodge_mem :
    letI := Module.compHom S f;
    letI := Module.compHom K f;
    letI := ringHomTensorAddCommGroup R S f Q;
    letI := ringHomTensorTargetModule R S f Q;
    letI := ringHomTensorAddCommGroup R S f P;
    letI := ringHomTensorTargetModule R S f P;
    ∀ z : K ⊗[R] P,
      idealCoefficientTensorInclusion R P S f K z ∈
        (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔
          J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) ↔
      ∀ b : t, ((normalCoefficientTensorEquiv R K l t P e z).2 b : S) ∈ J := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := ringHomTensorAddCommGroup R S f Q
  letI := ringHomTensorTargetModule R S f Q
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  intro z
  let E := normalOriginalSourceBaseChange R S f l t P e
  have he := normalTensorEnlargedHodge_native R S f I J l t P Q e hQ hIJ
  have hh : idealCoefficientTensorInclusion R P S f K z ∈
      (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • ⊤) ↔
      E (idealCoefficientTensorInclusion R P S f K z) ∈
        LinearMap.range (idealNormalInclusion S J l t) := by
    rw [← he]
    constructor
    · intro hz
      exact Submodule.mem_map.mpr ⟨_, hz, rfl⟩
    · intro hz
      obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.mp hz
      have hwz := E.injective hwe
      simpa only [hwz] using! hw
  rw [hh, idealNormalInclusion_mem_iff]
  change (∀ b : t, (normalOriginalSourceBaseChange R S f l t P e
    (idealCoefficientTensorInclusion R P S f K z)).2 b ∈ J) ↔ _
  rw [idealCoefficientTensor_coordinates R l t P e S f K z]
  rfl
end VasiuICM
