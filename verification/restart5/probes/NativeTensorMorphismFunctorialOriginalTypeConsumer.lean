import RequestProject.Reuse.NativeTensorMorphismFunctorial

noncomputable section
namespace VasiuICM
variable (A : Type*) (B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (P : Type*) [AddCommGroup P] [Module A P]

example :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f P
    ringHomTensorMap A B f P P (LinearMap.id : P →ₗ[A] P) = LinearMap.id :=
  ringHomTensorMap_id A B f P

variable (P1 : Type*) (P2 : Type*)
  [AddCommGroup P1] [Module A P1] [AddCommGroup P2] [Module A P2]

example
    (g : P →ₗ[A] P1) (h : P1 →ₗ[A] P2) :
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f P1
    letI := ringHomTensorAddCommGroup A B f P2
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f P1
    letI := ringHomTensorTargetModule A B f P2
    ringHomTensorMap A B f P P2 (h.comp g) =
      (ringHomTensorMap A B f P1 P2 h).comp (ringHomTensorMap A B f P P1 g) :=
  ringHomTensorMap_comp A B f P P1 P2 g h

example
    (Q : Submodule A P) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalOriginalSourceTensorHodgeMorphism A B f P P Q Q
      (LinearMap.id : P →ₗ[A] P) (fun q => q.property) = LinearMap.id :=
  normalOriginalSourceTensorHodgeMorphism_id A B f P Q

example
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
        (normalOriginalSourceTensorHodgeMorphism A B f P P1 Q Q1 g hg) :=
  normalOriginalSourceTensorHodgeMorphism_comp A B f P P1 P2 Q Q1 Q2 g h hg hh

end VasiuICM
