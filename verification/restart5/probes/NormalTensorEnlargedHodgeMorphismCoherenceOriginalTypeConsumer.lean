import RequestProject.Reuse.NormalTensorEnlargedHodgeMorphismCoherence
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA uB uP uP1 uP2
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B) (J : Ideal B)
  (P : Type uP) [AddCommGroup P] [Module A P]

variable (P1 : Type uP1) (P2 : Type uP2)
  [AddCommGroup P1] [Module A P1] [AddCommGroup P2] [Module A P2]

theorem consume_normalTensorEnlargedHodgeMorphism_id
    (Q : Submodule A P) :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    normalTensorEnlargedHodgeMorphism A B f J P P Q Q
      (LinearMap.id : P →ₗ[A] P) (fun q => q.property) = LinearMap.id := normalTensorEnlargedHodgeMorphism_id A B f J P Q

theorem consume_normalTensorEnlargedHodgeMorphism_comp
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
    normalTensorEnlargedHodgeMorphism A B f J P P2 Q Q2 (h.comp g)
      (fun q => hh ⟨g (q : P), hg q⟩) =
      (normalTensorEnlargedHodgeMorphism A B f J P1 P2 Q1 Q2 h hh).comp
        (normalTensorEnlargedHodgeMorphism A B f J P P1 Q Q1 g hg) := normalTensorEnlargedHodgeMorphism_comp A B f J P P1 P2 Q Q1 Q2 g h hg hh

end VasiuICM
