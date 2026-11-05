import RequestProject.Reuse.IdealCoefficientHodgeCoordinates
import RequestProject.Reuse.RingHomTensorRelativeHodge

noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uS uL uT uP
variable (R : Type uR) [CommRing R]
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (e : ((l → R) × (t → R)) ≃ₗ[R] P)
  (S : Type uS) [CommRing S] (f : R →+* S) (K : Ideal S)
  (I : Ideal R) (J : Ideal S) (Q : Submodule R P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion R I l t))
  (hIJ : I ≤ Ideal.comap f J)

def idealCoefficientRelativeHodgeEquiv :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ J) f;
  letI := ringHomTensorAddCommGroup R S f Q;
  letI := ringHomTensorTargetModule R S f Q;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorSourceModule R S f P;
  letI := ringHomTensorTargetModule R S f P;
  (ringHomTensorRelativeHodge R S f P (K ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f K)) ≃ₗ[R] ((l → K) × (t → ↥(K ⊓ J))) := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := Module.compHom ↥(K ⊓ J) f
  letI := ringHomTensorAddCommGroup R S f Q
  letI := ringHomTensorTargetModule R S f Q
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorSourceModule R S f P
  letI := ringHomTensorTargetModule R S f P
  let E := normalCoefficientTensorEquiv R K l t P e
  have hm := idealCoefficientTensor_hodge_mem R l t P e S f K I J Q hQ hIJ
  refine {
    toFun := fun z => ((E z).1, fun b => ⟨(E z).2 b, ⟨((E z).2 b).property, (hm z).mp z.property b⟩⟩)
    invFun := fun c => ⟨E.symm (c.1, fun b => ⟨c.2 b, (c.2 b).property.1⟩), ?_⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_
    map_smul' := ?_ }
  · intro x y
    apply Prod.ext
    · exact congrArg (fun c : (l → K) × (t → K) => c.1) (map_add E (x : K ⊗[R] P) (y : K ⊗[R] P))
    · funext b
      apply Subtype.ext
      exact congrArg (fun c : (l → K) × (t → K) => (c.2 b : S)) (map_add E (x : K ⊗[R] P) (y : K ⊗[R] P))
  · intro r x
    apply Prod.ext
    · exact congrArg (fun c : (l → K) × (t → K) => c.1) (map_smul E r (x : K ⊗[R] P))
    · funext b
      apply Subtype.ext
      exact congrArg (fun c : (l → K) × (t → K) => (c.2 b : S)) (map_smul E r (x : K ⊗[R] P))
  · rename_i c
    apply (hm _).mpr
    intro b
    change ((E (E.symm _)).2 b : S) ∈ J
    rw [LinearEquiv.apply_symm_apply]
    exact (c.2 b).property.2
  · intro z
    apply Subtype.ext
    apply E.injective
    simp only [LinearEquiv.apply_symm_apply]
  · intro c
    apply Prod.ext
    · change (E (E.symm _)).1 = c.1
      rw [LinearEquiv.apply_symm_apply]
    · funext b
      apply Subtype.ext
      change ((E (E.symm _)).2 b : S) = (c.2 b : S)
      rw [LinearEquiv.apply_symm_apply]

theorem idealCoefficientRelativeHodgeEquiv_fst :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ J) f;
  letI := ringHomTensorAddCommGroup R S f Q;
  letI := ringHomTensorTargetModule R S f Q;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorSourceModule R S f P;
  letI := ringHomTensorTargetModule R S f P;
  ∀ z : (ringHomTensorRelativeHodge R S f P (K ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f K)), ((idealCoefficientRelativeHodgeEquiv R l t P e S f K I J Q hQ hIJ) z).1 = (normalCoefficientTensorEquiv R K l t P e z).1 := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := Module.compHom ↥(K ⊓ J) f
  letI := ringHomTensorAddCommGroup R S f Q
  letI := ringHomTensorTargetModule R S f Q
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorSourceModule R S f P
  letI := ringHomTensorTargetModule R S f P
  intro z
  rfl

theorem idealCoefficientRelativeHodgeEquiv_snd_coe :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ J) f;
  letI := ringHomTensorAddCommGroup R S f Q;
  letI := ringHomTensorTargetModule R S f Q;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorSourceModule R S f P;
  letI := ringHomTensorTargetModule R S f P;
  ∀ (z : (ringHomTensorRelativeHodge R S f P (K ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f K))) (b : t), (((idealCoefficientRelativeHodgeEquiv R l t P e S f K I J Q hQ hIJ) z).2 b : S) = ((normalCoefficientTensorEquiv R K l t P e z).2 b : S) := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := Module.compHom ↥(K ⊓ J) f
  letI := ringHomTensorAddCommGroup R S f Q
  letI := ringHomTensorTargetModule R S f Q
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorSourceModule R S f P
  letI := ringHomTensorTargetModule R S f P
  intro z b
  rfl

theorem idealCoefficientRelativeHodgeEquiv_symm_inclusion :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ J) f;
  letI := ringHomTensorAddCommGroup R S f Q;
  letI := ringHomTensorTargetModule R S f Q;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorSourceModule R S f P;
  letI := ringHomTensorTargetModule R S f P;
  ∀ c : ((l → K) × (t → ↥(K ⊓ J))),
    idealCoefficientTensorInclusion R P S f K ((idealCoefficientRelativeHodgeEquiv R l t P e S f K I J Q hQ hIJ).symm c) =
      (normalOriginalSourceBaseChange R S f l t P e).symm
        (fun a => (c.1 a : S), fun b => (c.2 b : S)) := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := Module.compHom ↥(K ⊓ J) f
  letI := ringHomTensorAddCommGroup R S f Q
  letI := ringHomTensorTargetModule R S f Q
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorSourceModule R S f P
  letI := ringHomTensorTargetModule R S f P
  intro c
  apply (normalOriginalSourceBaseChange R S f l t P e).injective
  rw [idealCoefficientTensor_coordinates, LinearEquiv.apply_symm_apply]
  change idealCoefficientCoordinatesInclusion R l t S f K
    ((normalCoefficientTensorEquiv R K l t P e) ((normalCoefficientTensorEquiv R K l t P e).symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end VasiuICM
