import RequestProject.Reuse.NormalOriginalSourceMorphismReduction

noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uL uT uL2 uT2 uP uP2
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (l : Type uL) (t : Type uT) (l' : Type uL2) (t' : Type uT2)
  [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
  (P : Type uP) (P' : Type uP2)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (g : P →ₗ[A] P')

theorem normalOriginalSourceTensorMap_intertwining :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f P'
    ∀ x : ringHomTensorCarrier A B f P,
      normalOriginalSourceBaseChange A B f l' t' P' e' (ringHomTensorMap A B f P P' g x) =
        normalOriginalSourceMorphismReduction A B f l t l' t' P P' e e' g (normalOriginalSourceBaseChange A B f l t P e x) := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f P'
  intro x
  letI := f.toAlgebra
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b v =>
    change normalOriginalSourceBaseChange A B f l' t' P' e'
      (ringHomTensorMap A B f P P' g (ringHomTensorTmul A B f P b v)) =
        normalOriginalSourceMorphismReduction A B f l t l' t' P P' e e' g (normalOriginalSourceBaseChange A B f l t P e (ringHomTensorTmul A B f P b v))
    rw [ringHomTensorMap_tmul, normalOriginalSourceBaseChange_tmul,
      normalOriginalSourceBaseChange_tmul, map_smul,
      normalOriginalSourceMorphismReduction_readback]
  | add x y hx hy =>
    simp only [map_add, hx, hy]

end VasiuICM
