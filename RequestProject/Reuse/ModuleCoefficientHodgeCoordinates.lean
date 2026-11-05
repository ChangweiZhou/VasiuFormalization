import RequestProject.Reuse.IdealCoefficientHodgeCoordinates
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uS uC uL uN uP
variable (R : Type uR) [CommRing R]
  (C : Type uC) [AddCommGroup C] [Module R C]
  (l : Type uL) (n : Type uN) [Fintype l] [Fintype n]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (e : ((l → R) × (n → R)) ≃ₗ[R] P)
  (S : Type uS) [CommRing S] (f : R →+* S)

theorem moduleCoefficientTensor_coordinates :
  letI := Module.compHom S f
  ∀ (κ : C →ₗ[R] S) (z : C ⊗[R] P),
  normalOriginalSourceBaseChange R S f l n P e (κ.rTensor P z) =
    (fun a => κ ((normalCoefficientTensorEquiv R C l n P e z).1 a), fun a => κ ((normalCoefficientTensorEquiv R C l n P e z).2 a)) := by
  letI := Module.compHom S f
  intro κ z
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]; rfl
  | add z w hz hw => simp only [map_add, hz, hw, Prod.fst_add, Prod.snd_add, Pi.add_apply]; rfl
  | tmul c x =>
    change normalOriginalSourceBaseChange R S f l n P e (ringHomTensorTmul R S f P (κ c) x) = _
    rw [normalOriginalSourceBaseChange_tmul, normalCoefficientTensorEquiv_tmul]
    apply Prod.ext <;> funext a
    · change κ c * f ((e.symm x).1 a) = κ (((e.symm x).1 a) • c)
      rw [map_smul]; exact mul_comm _ _
    · change κ c * f ((e.symm x).2 a) = κ (((e.symm x).2 a) • c)
      rw [map_smul]; exact mul_comm _ _

variable (I : Ideal R) (J : Ideal S) (Q : Submodule R P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion R I l n))
  (hIJ : I ≤ Ideal.comap f J)

include hQ hIJ in
theorem moduleCoefficientTensor_hodge_mem :
  letI := Module.compHom S f
  letI := ringHomTensorAddCommGroup R S f Q
  letI := ringHomTensorTargetModule R S f Q
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  ∀ (κ : C →ₗ[R] S) (z : C ⊗[R] P),
  κ.rTensor P z ∈ (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔
    J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) ↔
  ∀ a : n, κ ((normalCoefficientTensorEquiv R C l n P e z).2 a) ∈ J := by
  letI := Module.compHom S f
  letI := ringHomTensorAddCommGroup R S f Q
  letI := ringHomTensorTargetModule R S f Q
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorTargetModule R S f P
  intro κ z
  let E := normalOriginalSourceBaseChange R S f l n P e
  have he := normalTensorEnlargedHodge_native R S f I J l n P Q e hQ hIJ
  have hh : κ.rTensor P z ∈ (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • ⊤) ↔
      E (κ.rTensor P z) ∈ LinearMap.range (idealNormalInclusion S J l n) := by
    rw [← he]
    constructor
    · intro hz
      exact Submodule.mem_map.mpr ⟨_, hz, rfl⟩
    · intro hz
      obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.mp hz
      exact E.injective hwe ▸ hw
  rw [hh, idealNormalInclusion_mem_iff]
  change (∀ a : n, (normalOriginalSourceBaseChange R S f l n P e (κ.rTensor P z)).2 a ∈ J) ↔ _
  rw [moduleCoefficientTensor_coordinates R C l n P e S f κ z]

end VasiuICM
