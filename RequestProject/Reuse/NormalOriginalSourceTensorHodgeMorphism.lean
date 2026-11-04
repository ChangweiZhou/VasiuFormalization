import RequestProject.Reuse.NormalOriginalSourceTensorOperators

noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uP uP2
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (P : Type uP) (P' : Type uP2)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (Q : Submodule A P) (Q' : Submodule A P')
  (g : P →ₗ[A] P') (hg : ∀ q : Q, g (q : P) ∈ Q')

include hg

theorem normalOriginalSourceTensorMap_preserves_hodge :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ x : ringHomTensorCarrier A B f P, x ∈ LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) →
      ringHomTensorMap A B f P P' g x ∈ LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f Q'
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f Q'
  letI := ringHomTensorTargetModule A B f P'
  intro x hx
  obtain ⟨z, rfl⟩ := hx
  letI := f.toAlgebra
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | tmul b q =>
    change ringHomTensorMap A B f P P' g
      (ringHomTensorMap A B f Q P Q.subtype (ringHomTensorTmul A B f Q b q)) ∈ LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype)
    rw [ringHomTensorMap_tmul, ringHomTensorMap_tmul]
    exact ⟨ringHomTensorTmul A B f Q' b ⟨g (q : P), hg q⟩, rfl⟩
  | add z w hz hw =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hz hw

def normalOriginalSourceTensorHodgeMorphism :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)) →ₗ[B] (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype)) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f Q'
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f Q'
  letI := ringHomTensorTargetModule A B f P'
  exact ((ringHomTensorMap A B f P P' g).comp (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype)).subtype).codRestrict
    (LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype)) (fun q => normalOriginalSourceTensorMap_preserves_hodge A B f P P' Q Q' g hg q q.property)

theorem normalOriginalSourceTensorHodgeMorphism_coe :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
      ((normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' g hg q : LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype)) : ringHomTensorCarrier A B f P') =
        ringHomTensorMap A B f P P' g (q : ringHomTensorCarrier A B f P) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f Q'
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f Q'
  letI := ringHomTensorTargetModule A B f P'
  intro q
  rfl

theorem normalOriginalSourceTensorHodgeMorphism_generator :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ q : Q,
      normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' g hg (normalOriginalSourceTensorHodgeGenerator A B f P Q q) =
        normalOriginalSourceTensorHodgeGenerator A B f P' Q' ⟨g (q : P), hg q⟩ := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f Q'
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f Q'
  letI := ringHomTensorTargetModule A B f P'
  intro q
  apply Subtype.ext
  change ringHomTensorMap A B f P P' g (ringHomTensorTmul A B f P 1 (q : P)) =
    ringHomTensorTmul A B f P' 1 (g (q : P))
  exact ringHomTensorMap_tmul A B f P P' g 1 (q : P)

end VasiuICM
