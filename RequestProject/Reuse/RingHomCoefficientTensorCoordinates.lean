import RequestProject.Reuse.RingHomCoefficientTensorEquiv
import RequestProject.Reuse.IdealCoefficientHodgeCoordinates
noncomputable section
namespace VasiuICM
open TensorProduct
universe uR uS uT uC uK uP uL uN
variable (R : Type uR) (S : Type uS) (T : Type uT)
  [CommRing R] [CommRing S] [CommRing T]
  (i : R →+* S) (g : S →+* T)
  (C : Type uC) [AddCommGroup C] [Module R C]
  (K : Type uK) [AddCommGroup K] [Module T K]
  (l : Type uL) (n : Type uN) [Fintype l] [Fintype n]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (eP : ((l → R) × (n → R)) ≃ₗ[R] P)

theorem ringHomCoefficientTensorEquiv_coordinates :
  letI := Module.compHom K g
  letI := Module.compHom K (g.comp i)
  ∀ eC : C ≃ₗ[R] K,
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  ∀ z : C ⊗[R] P,
  normalCoefficientTensorEquiv S K l n (ringHomTensorCarrier R S i P)
    (normalOriginalSourceBaseChange R S i l n P eP).symm
    (ringHomCoefficientTensorEquiv R S T i g C K P eC z) =
  (fun a => eC ((normalCoefficientTensorEquiv R C l n P eP z).1 a),
   fun a => eC ((normalCoefficientTensorEquiv R C l n P eP z).2 a)) := by
  letI := Module.compHom K g
  letI := Module.compHom K (g.comp i)
  intro eC
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorTargetModule R S i P
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]; rfl
  | add z w hz hw => simp only [map_add, hz, hw, Prod.fst_add, Prod.snd_add, Pi.add_apply]; rfl
  | tmul z x =>
    rw [ringHomCoefficientTensorEquiv_tmul, normalCoefficientTensorEquiv_tmul,
      normalCoefficientTensorEquiv_tmul]
    change (fun a => ((normalOriginalSourceBaseChange R S i l n P eP)
        (ringHomTensorTmul R S i P 1 x)).1 a • eC z,
      fun a => ((normalOriginalSourceBaseChange R S i l n P eP)
        (ringHomTensorTmul R S i P 1 x)).2 a • eC z) = _
    rw [normalOriginalSourceBaseChange_tmul, one_smul]
    apply Prod.ext <;> funext a
    · change i ((eP.symm x).1 a) • eC z = eC (((eP.symm x).1 a) • z)
      rw [map_smul]
      rfl
    · change i ((eP.symm x).2 a) • eC z = eC (((eP.symm x).2 a) • z)
      rw [map_smul]
      rfl

end VasiuICM
