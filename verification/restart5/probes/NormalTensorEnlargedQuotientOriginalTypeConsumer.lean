import RequestProject.Reuse.NormalTensorEnlargedQuotient
set_option pp.universes true
noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uL uT uP
variable (A : Type uA) (B : Type uB) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (P : Type uP) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : I ≤ Ideal.comap f J)

include hQ hIJ

def consume_normalTensorEnlargedQuotientEquiv :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ((ringHomTensorCarrier A B f P) ⧸ ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))))) ≃ₗ[B] (((l → B) × (t → B)) ⧸ (LinearMap.range (idealNormalInclusion B J l t))) := normalTensorEnlargedQuotientEquiv A B f I J l t P Q e hQ hIJ

def consume_normalTensorEnlargedQuotientResidueEquiv :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
    letI := idealNormalQuotientModule B J l t
    ((ringHomTensorCarrier A B f P) ⧸ ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))))) ≃ₗ[B ⧸ J] (((l → B) × (t → B)) ⧸ (LinearMap.range (idealNormalInclusion B J l t))) := normalTensorEnlargedQuotientResidueEquiv A B f I J l t P Q e hQ hIJ

def consume_normalTensorEnlargedQuotientCoordinates :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
    ((ringHomTensorCarrier A B f P) ⧸ ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))))) ≃ₗ[B ⧸ J] (t → B ⧸ J) := normalTensorEnlargedQuotientCoordinates A B f I J l t P Q e hQ hIJ

def consume_normalTensorEnlargedQuotientCoordinates_mk :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
    ∀ v : ringHomTensorCarrier A B f P,
      normalTensorEnlargedQuotientCoordinates A B f I J l t P Q e hQ hIJ (Submodule.Quotient.mk (p := (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) v) =
        fun j => Ideal.Quotient.mk J ((normalOriginalSourceBaseChange A B f l t P e v).2 j) := normalTensorEnlargedQuotientCoordinates_mk A B f I J l t P Q e hQ hIJ

def consume_normalTensorEnlargedQuotientBasis :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
    Module.Basis t (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))))) := normalTensorEnlargedQuotientBasis A B f I J l t P Q e hQ hIJ

def consume_normalTensorEnlargedQuotient_finite_free :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
    Module.Finite (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))))) ∧
      Module.Free (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))))) := normalTensorEnlargedQuotient_finite_free A B f I J l t P Q e hQ hIJ

end VasiuICM
