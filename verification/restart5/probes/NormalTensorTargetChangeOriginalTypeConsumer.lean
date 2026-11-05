import RequestProject.Reuse.NormalTensorTargetChange
noncomputable section
namespace TensorTargetChangeConsumer
open VasiuICM
universe uA uB uC uL uT uP
variable (A : Type uA) (B : Type uB) (C : Type uC)
  [CommRing A] [CommRing B] [CommRing C]
  (f : A →+* B) (g : B →+* C) (h : A →+* C)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)


universe uL2 uT2 uD
variable (l2 : Type uL2) (t2 : Type uT2) [Fintype l2] [Fintype t2]
  (e2 : ((l2 → A) × (t2 → A)) ≃ₗ[A] P)
  (D : Type uD) [CommRing D] (k : C →+* D) (j : A →+* D)

def consume_normalTensorTargetChange :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h P
    ringHomTensorCarrier A B f P →ₛₗ[g] ringHomTensorCarrier A C h P := by
  exact VasiuICM.normalTensorTargetChange A B C f g h l t P e

theorem consume_normalTensorTargetChange_tmul (hgf : ∀ a, g (f a) = h a) (b : B) (v : P) :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h P
    normalTensorTargetChange A B C f g h l t P e (ringHomTensorTmul A B f P b v) =
      ringHomTensorTmul A C h P (g b) v := by
  exact VasiuICM.normalTensorTargetChange_tmul A B C f g h l t P e hgf b v

theorem consume_normalTensorTargetChange_id :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    normalTensorTargetChange A B B f (RingHom.id B) f l t P e =
      (LinearMap.id : ringHomTensorCarrier A B f P →ₗ[B] ringHomTensorCarrier A B f P) := by
  exact VasiuICM.normalTensorTargetChange_id A B f l t P e

theorem consume_normalTensorTargetChange_coordinate_independent (hgf : ∀ a, g (f a) = h a) :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h P
    normalTensorTargetChange A B C f g h l t P e =
      normalTensorTargetChange A B C f g h l2 t2 P e2 := by
  exact VasiuICM.normalTensorTargetChange_coordinate_independent A B C f g h l t P e l2 t2 e2 hgf

theorem consume_normalTensorTargetChange_comp :
    letI : RingHomCompTriple g k (k.comp g) := ⟨rfl⟩
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A C h P
    letI := ringHomTensorAddCommGroup A D j P
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A C h P
    letI := ringHomTensorTargetModule A D j P
    ((normalTensorTargetChange A C D h k j l t P e).comp
      (normalTensorTargetChange A B C f g h l t P e) :
      ringHomTensorCarrier A B f P →ₛₗ[k.comp g] ringHomTensorCarrier A D j P) =
      normalTensorTargetChange A B D f (k.comp g) j l t P e := by
  exact VasiuICM.normalTensorTargetChange_comp A B C f g h l t P e D k j

end TensorTargetChangeConsumer
