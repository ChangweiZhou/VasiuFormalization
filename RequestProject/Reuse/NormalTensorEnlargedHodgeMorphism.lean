import RequestProject.Reuse.NormalOriginalSourceTensorHodgeMorphism
import RequestProject.Reuse.NormalTensorEnlargedOperatorSquares
noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uP uP2
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B) (J : Ideal B)
  (P : Type uP) (P' : Type uP2)
  [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (Q : Submodule A P) (Q' : Submodule A P')
  (g : P →ₗ[A] P') (hg : ∀ q : Q, g (q : P) ∈ Q')

include hg

theorem normalTensorEnlargedHodgeMorphism_preserves :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ x : (ringHomTensorCarrier A B f P), x ∈ ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) → (ringHomTensorMap A B f P P' g) x ∈ ((LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P'))) : Submodule B (ringHomTensorCarrier A B f P')) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f Q'
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f Q'
  letI := ringHomTensorTargetModule A B f P'
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  apply Submodule.add_mem
  · exact Submodule.mem_sup_left (normalOriginalSourceTensorMap_preserves_hodge A B f P P' Q Q' g hg y hy)
  · apply Submodule.mem_sup_right
    refine Submodule.smul_induction_on' hz ?_ ?_
    · intro a ha v hv
      rw [map_smul]
      exact Submodule.smul_mem_smul ha (Submodule.mem_top)
    · intro v hv w hw ihv ihw
      rw [map_add]
      exact Submodule.add_mem _ ihv ihw

def normalTensorEnlargedHodgeMorphism :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)) →ₗ[B] ↥((LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P'))) : Submodule B (ringHomTensorCarrier A B f P')) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorAddCommGroup A B f Q'
  letI := ringHomTensorAddCommGroup A B f P'
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := ringHomTensorTargetModule A B f Q'
  letI := ringHomTensorTargetModule A B f P'
  exact ((ringHomTensorMap A B f P P' g).comp ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)).subtype).codRestrict ((LinearMap.range (ringHomTensorMap A B f Q' P' Q'.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P'))) : Submodule B (ringHomTensorCarrier A B f P'))
    (fun q => normalTensorEnlargedHodgeMorphism_preserves A B f J P P' Q Q' g hg q q.property)

theorem normalTensorEnlargedHodgeMorphism_coe :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ q : ↥((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))) : Submodule B (ringHomTensorCarrier A B f P)), (normalTensorEnlargedHodgeMorphism A B f J P P' Q Q' g hg q : (ringHomTensorCarrier A B f P')) = (ringHomTensorMap A B f P P' g) (q : (ringHomTensorCarrier A B f P)) := by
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

theorem normalTensorEnlargedHodgeMorphism_generator :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ q : Q,
      normalTensorEnlargedHodgeMorphism A B f J P P' Q Q' g hg (normalTensorEnlargedHodgeGenerator A B f J P Q q) =
      normalTensorEnlargedHodgeGenerator A B f J P' Q' ⟨g (q : P), hg q⟩ := by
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
  rfl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.normalTensorEnlargedHodgeMorphism_preserves
#print axioms VasiuICM.normalTensorEnlargedHodgeMorphism_preserves
#check @VasiuICM.normalTensorEnlargedHodgeMorphism
#print axioms VasiuICM.normalTensorEnlargedHodgeMorphism
#check @VasiuICM.normalTensorEnlargedHodgeMorphism_coe
#print axioms VasiuICM.normalTensorEnlargedHodgeMorphism_coe
#check @VasiuICM.normalTensorEnlargedHodgeMorphism_generator
#print axioms VasiuICM.normalTensorEnlargedHodgeMorphism_generator
