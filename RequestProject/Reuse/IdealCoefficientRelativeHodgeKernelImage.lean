import RequestProject.Reuse.IdealCoefficientRelativeHodgeNaturality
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

theorem idealCoefficientRelativeHodgeMap_kernel_image :
  letI := Module.compHom ↥(K ⊓ RingHom.ker g) f;
  letI := Module.compHom ↥((K ⊓ RingHom.ker g) ⊓ J) f;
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
  ∀ x : (ringHomTensorRelativeHodge R S f P (K ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f K)),
    (idealCoefficientRelativeHodgeMap R l n P e S T f g h hgf K J KT JT hK hJ I Q hQ hIJ hIJT) x = 0 ↔ ∃ y : (ringHomTensorRelativeHodge R S f P (↥(K ⊓ RingHom.ker g) ⊗[R] P) (LinearMap.range (ringHomTensorMap R S f Q P Q.subtype) ⊔ J • (⊤ : Submodule S (ringHomTensorCarrier R S f P))) (idealCoefficientTensorInclusion R P S f (K ⊓ RingHom.ker g))), (idealCoefficientRelativeHodgeMap R l n P e S S f (RingHom.id S) f (fun _ => rfl) (K ⊓ RingHom.ker g) J K J inf_le_left le_rfl I Q hQ hIJ hIJ) y = x := by
  letI := Module.compHom ↥(K ⊓ RingHom.ker g) f
  letI := Module.compHom ↥((K ⊓ RingHom.ker g) ⊓ J) f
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
  intro x
  have hk : (idealCoefficientRelativeHodgeMap R l n P e S T f g h hgf K J KT JT hK hJ I Q hQ hIJ hIJT) x = 0 ↔
      (∀ a : l, (((idealCoefficientRelativeHodgeEquiv R l n P e S f K I J Q hQ hIJ) x).1 a : S) ∈ RingHom.ker g) ∧
      (∀ b : n, (((idealCoefficientRelativeHodgeEquiv R l n P e S f K I J Q hQ hIJ) x).2 b : S) ∈ RingHom.ker g) := by
    constructor
    · intro hx
      apply (idealCoefficientHodgeMap_kernel_iff S T g K J KT JT hK hJ l n _).mp
      rw [← idealCoefficientRelativeHodgeMap_coordinates R l n P e S T f g h hgf K J KT JT hK hJ I Q hQ hIJ hIJT x, hx, map_zero]
    · intro hx
      apply (idealCoefficientRelativeHodgeEquiv R l n P e T h KT I JT Q hQ hIJT).injective
      rw [map_zero, idealCoefficientRelativeHodgeMap_coordinates]
      exact (idealCoefficientHodgeMap_kernel_iff S T g K J KT JT hK hJ l n _).mpr hx
  rw [hk]
  constructor
  · rintro ⟨ha, hb⟩
    let c := (idealCoefficientRelativeHodgeEquiv R l n P e S f K I J Q hQ hIJ) x
    let d : (l → ↥(K ⊓ RingHom.ker g)) × (n → ↥((K ⊓ RingHom.ker g) ⊓ J)) :=
      (fun a => ⟨c.1 a, ⟨(c.1 a).property, ha a⟩⟩,
       fun b => ⟨c.2 b, ⟨⟨(c.2 b).property.1, hb b⟩, (c.2 b).property.2⟩⟩)
    refine ⟨(idealCoefficientRelativeHodgeEquiv R l n P e S f (K ⊓ RingHom.ker g) I J Q hQ hIJ).symm d, ?_⟩
    apply (idealCoefficientRelativeHodgeEquiv R l n P e S f K I J Q hQ hIJ).injective
    rw [idealCoefficientRelativeHodgeMap_coordinates, LinearEquiv.apply_symm_apply]
    apply Prod.ext <;> funext a <;> apply Subtype.ext <;> rfl
  · rintro ⟨y, rfl⟩
    rw [idealCoefficientRelativeHodgeMap_coordinates]
    constructor
    · intro a
      exact (((idealCoefficientRelativeHodgeEquiv R l n P e S f (K ⊓ RingHom.ker g) I J Q hQ hIJ) y).1 a).property.2
    · intro b
      exact (((idealCoefficientRelativeHodgeEquiv R l n P e S f (K ⊓ RingHom.ker g) I J Q hQ hIJ) y).2 b).property.1.2

end VasiuICM
set_option pp.universes true
#check @VasiuICM.idealCoefficientRelativeHodgeMap_kernel_image
#print axioms VasiuICM.idealCoefficientRelativeHodgeMap_kernel_image
