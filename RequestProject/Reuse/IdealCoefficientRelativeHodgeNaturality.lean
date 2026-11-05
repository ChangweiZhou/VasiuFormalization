import RequestProject.Reuse.IdealCoefficientRelativeHodgeEquiv
import RequestProject.Reuse.IdealCoefficientHodgeMapExactness

noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uS uT uL uN uP
variable (R : Type uR) [CommRing R]
  (l : Type uL) (n : Type uN) [Fintype l] [Fintype n]
  (P : Type uP) [AddCommGroup P] [Module R P]
  (e : ((l → R) × (n → R)) ≃ₗ[R] P)
  (S : Type uS) (T : Type uT) [CommRing S] [CommRing T]
  (f : R →+* S) (g : S →+* T) (h : R →+* T)
  (hgf : ∀ r, g (f r) = h r)
  (K J : Ideal S) (KT JT : Ideal T)
  (hK : K ≤ Ideal.comap g KT) (hJ : J ≤ Ideal.comap g JT)
  (I : Ideal R) (Q : Submodule R P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion R I l n))
  (hIJ : I ≤ Ideal.comap f J) (hIJT : I ≤ Ideal.comap h JT)

def idealCoefficientChangeLinear :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom T h;
  letI := Module.compHom KT h;
  K →ₗ[R] KT := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := Module.compHom T h
  letI := Module.compHom KT h
  exact {
    toFun := fun z => ⟨g z, hK z.property⟩
    map_add' := fun x y => Subtype.ext (map_add g (x : S) (y : S))
    map_smul' := by
      intro r z
      apply Subtype.ext
      change g (f r * (z : S)) = h r * g z
      rw [map_mul, hgf] }

def idealCoefficientChangeTensor :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom T h;
  letI := Module.compHom KT h;
  K ⊗[R] P →ₗ[R] KT ⊗[R] P := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := Module.compHom T h
  letI := Module.compHom KT h
  exact (idealCoefficientChangeLinear R S T f g h hgf K KT hK).rTensor P

theorem idealCoefficientChangeTensor_coordinates :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom T h;
  letI := Module.compHom KT h;
  ∀ z : K ⊗[R] P,
    normalCoefficientTensorEquiv R KT l n P e ((idealCoefficientChangeTensor R P S T f g h hgf K KT hK) z) =
      (fun a => (idealCoefficientChangeLinear R S T f g h hgf K KT hK) ((normalCoefficientTensorEquiv R K l n P e z).1 a),
       fun b => (idealCoefficientChangeLinear R S T f g h hgf K KT hK) ((normalCoefficientTensorEquiv R K l n P e z).2 b)) := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := Module.compHom T h
  letI := Module.compHom KT h
  intro z
  induction z using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    apply Prod.ext <;> funext a <;> exact (map_zero (idealCoefficientChangeLinear R S T f g h hgf K KT hK)).symm
  | tmul k x =>
    change normalCoefficientTensorEquiv R KT l n P e ((idealCoefficientChangeLinear R S T f g h hgf K KT hK) k ⊗ₜ[R] x) = _
    rw [normalCoefficientTensorEquiv_tmul, normalCoefficientTensorEquiv_tmul]
    apply Prod.ext <;> funext a <;> exact (map_smul (idealCoefficientChangeLinear R S T f g h hgf K KT hK) _ _).symm
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    apply Prod.ext <;> funext a <;> exact (map_add (idealCoefficientChangeLinear R S T f g h hgf K KT hK) _ _).symm

def idealCoefficientRelativeHodgeMap :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ J) f;
  letI := Module.compHom T h;
  letI := Module.compHom KT h;
  letI := Module.compHom ↥(KT ⊓ JT) h;
  letI := ringHomTensorAddCommGroup R S f Q;
  letI := ringHomTensorTargetModule R S f Q;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorSourceModule R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup R T h Q;
  letI := ringHomTensorTargetModule R T h Q;
  letI := ringHomTensorAddCommGroup R T h P;
  letI := ringHomTensorSourceModule R T h P;
  letI := ringHomTensorTargetModule R T h P;
  (ringHomTensorRelativeHodge R S f P (K ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f K)) →ₗ[R] (ringHomTensorRelativeHodge R T h P (KT ⊗[R] P) (LinearMap.range (ringHomTensorMap R T h Q P Q.subtype) ⊔ JT • (⊤ : Submodule T (ringHomTensorCarrier R T h P))) (idealCoefficientTensorInclusion R P T h KT)) := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := Module.compHom ↥(K ⊓ J) f
  letI := Module.compHom T h
  letI := Module.compHom KT h
  letI := Module.compHom ↥(KT ⊓ JT) h
  letI := ringHomTensorAddCommGroup R S f Q
  letI := ringHomTensorTargetModule R S f Q
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorSourceModule R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R T h Q
  letI := ringHomTensorTargetModule R T h Q
  letI := ringHomTensorAddCommGroup R T h P
  letI := ringHomTensorSourceModule R T h P
  letI := ringHomTensorTargetModule R T h P
  refine {
    toFun := fun z => ⟨(idealCoefficientChangeTensor R P S T f g h hgf K KT hK) z, ?_⟩
    map_add' := fun x y => Subtype.ext ((idealCoefficientChangeTensor R P S T f g h hgf K KT hK).map_add x y)
    map_smul' := fun r x => Subtype.ext ((idealCoefficientChangeTensor R P S T f g h hgf K KT hK).map_smul r x) }
  apply (idealCoefficientTensor_hodge_mem R l n P e T h KT I JT Q hQ hIJT _).mpr
  intro b
  rw [idealCoefficientChangeTensor_coordinates]
  exact hJ ((idealCoefficientTensor_hodge_mem R l n P e S f K I J Q hQ hIJ z).mp z.property b)

theorem idealCoefficientRelativeHodgeMap_coordinates :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ J) f;
  letI := Module.compHom T h;
  letI := Module.compHom KT h;
  letI := Module.compHom ↥(KT ⊓ JT) h;
  letI := ringHomTensorAddCommGroup R S f Q;
  letI := ringHomTensorTargetModule R S f Q;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorSourceModule R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup R T h Q;
  letI := ringHomTensorTargetModule R T h Q;
  letI := ringHomTensorAddCommGroup R T h P;
  letI := ringHomTensorSourceModule R T h P;
  letI := ringHomTensorTargetModule R T h P;
  ∀ z : (ringHomTensorRelativeHodge R S f P (K ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f K)), (idealCoefficientRelativeHodgeEquiv R l n P e T h KT I JT Q hQ hIJT) ((idealCoefficientRelativeHodgeMap R l n P e S T f g h hgf K J KT JT hK hJ I Q hQ hIJ hIJT) z) = (idealCoefficientHodgeMap S T g K J KT JT hK hJ l n) ((idealCoefficientRelativeHodgeEquiv R l n P e S f K I J Q hQ hIJ) z) := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := Module.compHom ↥(K ⊓ J) f
  letI := Module.compHom T h
  letI := Module.compHom KT h
  letI := Module.compHom ↥(KT ⊓ JT) h
  letI := ringHomTensorAddCommGroup R S f Q
  letI := ringHomTensorTargetModule R S f Q
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorSourceModule R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R T h Q
  letI := ringHomTensorTargetModule R T h Q
  letI := ringHomTensorAddCommGroup R T h P
  letI := ringHomTensorSourceModule R T h P
  letI := ringHomTensorTargetModule R T h P
  intro z
  apply Prod.ext
  · funext a
    apply Subtype.ext
    change ((normalCoefficientTensorEquiv R KT l n P e ((idealCoefficientChangeTensor R P S T f g h hgf K KT hK) z)).1 a : T) = _
    rw [idealCoefficientChangeTensor_coordinates]
    rfl
  · funext b
    apply Subtype.ext
    change ((normalCoefficientTensorEquiv R KT l n P e ((idealCoefficientChangeTensor R P S T f g h hgf K KT hK) z)).2 b : T) = _
    rw [idealCoefficientChangeTensor_coordinates]
    rfl

theorem idealCoefficientRelativeHodgeMap_surjective
    (hKlift : ∀ y : KT, ∃ x : K, g x = (y : T))
    (hKJlift : ∀ y : ↥(KT ⊓ JT), ∃ x : ↥(K ⊓ J), g x = (y : T)) :
  letI := Module.compHom S f;
  letI := Module.compHom K f;
  letI := Module.compHom ↥(K ⊓ J) f;
  letI := Module.compHom T h;
  letI := Module.compHom KT h;
  letI := Module.compHom ↥(KT ⊓ JT) h;
  letI := ringHomTensorAddCommGroup R S f Q;
  letI := ringHomTensorTargetModule R S f Q;
  letI := ringHomTensorAddCommGroup R S f P;
  letI := ringHomTensorSourceModule R S f P;
  letI := ringHomTensorTargetModule R S f P;
  letI := ringHomTensorAddCommGroup R T h Q;
  letI := ringHomTensorTargetModule R T h Q;
  letI := ringHomTensorAddCommGroup R T h P;
  letI := ringHomTensorSourceModule R T h P;
  letI := ringHomTensorTargetModule R T h P;
  Function.Surjective (idealCoefficientRelativeHodgeMap R l n P e S T f g h hgf K J KT JT hK hJ I Q hQ hIJ hIJT) := by
  letI := Module.compHom S f
  letI := Module.compHom K f
  letI := Module.compHom ↥(K ⊓ J) f
  letI := Module.compHom T h
  letI := Module.compHom KT h
  letI := Module.compHom ↥(KT ⊓ JT) h
  letI := ringHomTensorAddCommGroup R S f Q
  letI := ringHomTensorTargetModule R S f Q
  letI := ringHomTensorAddCommGroup R S f P
  letI := ringHomTensorSourceModule R S f P
  letI := ringHomTensorTargetModule R S f P
  letI := ringHomTensorAddCommGroup R T h Q
  letI := ringHomTensorTargetModule R T h Q
  letI := ringHomTensorAddCommGroup R T h P
  letI := ringHomTensorSourceModule R T h P
  letI := ringHomTensorTargetModule R T h P
  intro y
  obtain ⟨c, hc⟩ := idealCoefficientHodgeMap_surjective S T g K J KT JT hK hJ l n hKlift hKJlift ((idealCoefficientRelativeHodgeEquiv R l n P e T h KT I JT Q hQ hIJT) y)
  refine ⟨(idealCoefficientRelativeHodgeEquiv R l n P e S f K I J Q hQ hIJ).symm c, ?_⟩
  apply (idealCoefficientRelativeHodgeEquiv R l n P e T h KT I JT Q hQ hIJT).injective
  rw [idealCoefficientRelativeHodgeMap_coordinates, LinearEquiv.apply_symm_apply]
  exact hc

end VasiuICM
