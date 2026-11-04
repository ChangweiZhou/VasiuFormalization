import RequestProject.Reuse.NormalOriginalSourceTensorHodgeMorphism

noncomputable section
namespace VasiuICM
universe uA uB uP uP1 uP2
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (P : Type uP) [AddCommGroup P] [Module A P]

theorem ringHomTensorMap_id :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    ringHomTensorMap A B f P P (LinearMap.id : P →ₗ[A] P) = LinearMap.id := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f P
  letI := f.toAlgebra
  change (LinearMap.id : P →ₗ[A] P).baseChange B = LinearMap.id
  exact LinearMap.baseChange_id

variable (P1 : Type uP1) (P2 : Type uP2)
  [AddCommGroup P1] [Module A P1] [AddCommGroup P2] [Module A P2]

theorem ringHomTensorMap_comp
    (g : P →ₗ[A] P1) (h : P1 →ₗ[A] P2) :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f P1
    letI := ringHomTensorAddCommGroup A B f P2
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f P1
    letI := ringHomTensorTargetModule A B f P2
    ringHomTensorMap A B f P P2 (h.comp g) =
      (ringHomTensorMap A B f P1 P2 h).comp (ringHomTensorMap A B f P P1 g) := by
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f P1
  letI := ringHomTensorAddCommGroup A B f P2
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f P1
  letI := ringHomTensorTargetModule A B f P2
  letI := f.toAlgebra
  change (h.comp g).baseChange B = (h.baseChange B).comp (g.baseChange B)
  exact LinearMap.baseChange_comp g h

theorem normalOriginalSourceTensorHodgeMorphism_id
    (Q : Submodule A P) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorHodgeMorphism A B f P P Q Q
      (LinearMap.id : P →ₗ[A] P) (fun q => q.property) = LinearMap.id := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  change ringHomTensorMap A B f P P (LinearMap.id : P →ₗ[A] P)
    (q : ringHomTensorCarrier A B f P) = (q : ringHomTensorCarrier A B f P)
  rw [ringHomTensorMap_id]
  rfl

theorem normalOriginalSourceTensorHodgeMorphism_comp
    (Q : Submodule A P) (Q1 : Submodule A P1) (Q2 : Submodule A P2)
    (g : P →ₗ[A] P1) (h : P1 →ₗ[A] P2)
    (hg : ∀ q : Q, g (q : P) ∈ Q1)
    (hh : ∀ q : Q1, h (q : P1) ∈ Q2) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q1
    letI := ringHomTensorAddCommGroup A B f P1
    letI := ringHomTensorAddCommGroup A B f Q2
    letI := ringHomTensorAddCommGroup A B f P2
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q1
    letI := ringHomTensorTargetModule A B f P1
    letI := ringHomTensorTargetModule A B f Q2
    letI := ringHomTensorTargetModule A B f P2
    normalOriginalSourceTensorHodgeMorphism A B f P P2 Q Q2 (h.comp g)
      (fun q => hh ⟨g (q : P), hg q⟩) =
      (normalOriginalSourceTensorHodgeMorphism A B f P1 P2 Q1 Q2 h hh).comp
        (normalOriginalSourceTensorHodgeMorphism A B f P P1 Q Q1 g hg) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f Q1
  letI := ringHomTensorAddCommGroup A B f P1
  letI := ringHomTensorAddCommGroup A B f Q2
  letI := ringHomTensorAddCommGroup A B f P2
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f Q1
  letI := ringHomTensorTargetModule A B f P1
  letI := ringHomTensorTargetModule A B f Q2
  letI := ringHomTensorTargetModule A B f P2
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  change ringHomTensorMap A B f P P2 (h.comp g) (q : ringHomTensorCarrier A B f P) =
    ringHomTensorMap A B f P1 P2 h
      (ringHomTensorMap A B f P P1 g (q : ringHomTensorCarrier A B f P))
  rw [ringHomTensorMap_comp]
  rfl

end VasiuICM
