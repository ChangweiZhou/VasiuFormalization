import RequestProject.Reuse.NormalTensorEnlargedHodge
import RequestProject.Reuse.OriginalSubmoduleQuotientFactor
import RequestProject.Reuse.IdealNormalQuotientAction
import Mathlib.LinearAlgebra.Quotient.Basic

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

def normalTensorEnlargedQuotientEquiv :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    ((ringHomTensorCarrier A B f P) ⧸ ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))))) ≃ₗ[B] (((l → B) × (t → B)) ⧸ (LinearMap.range (idealNormalInclusion B J l t))) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  exact Submodule.Quotient.equiv ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) (LinearMap.range (idealNormalInclusion B J l t))
    (normalOriginalSourceBaseChange A B f l t P e) (normalTensorEnlargedHodge_native A B f I J l t P Q e hQ hIJ)

def normalTensorEnlargedQuotientResidueEquiv :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
    letI := idealNormalQuotientModule B J l t
    ((ringHomTensorCarrier A B f P) ⧸ ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))))) ≃ₗ[B ⧸ J] (((l → B) × (t → B)) ⧸ (LinearMap.range (idealNormalInclusion B J l t))) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
    ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
  letI := idealNormalQuotientModule B J l t
  let E := normalTensorEnlargedQuotientEquiv A B f I J l t P Q e hQ hIJ
  refine { E.toAddEquiv with map_smul' := ?_ }
  intro a x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  change E (r • x) = r • E x
  exact E.map_smul r x

def normalTensorEnlargedQuotientCoordinates :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
    ((ringHomTensorCarrier A B f P) ⧸ ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))))) ≃ₗ[B ⧸ J] (t → B ⧸ J) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
    ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
  letI := idealNormalQuotientModule B J l t
  exact (normalTensorEnlargedQuotientResidueEquiv A B f I J l t P Q e hQ hIJ).trans
    (idealNormalQuotientResidueEquiv B J l t)

theorem normalTensorEnlargedQuotientCoordinates_mk :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
    ∀ v : ringHomTensorCarrier A B f P,
      normalTensorEnlargedQuotientCoordinates A B f I J l t P Q e hQ hIJ (Submodule.Quotient.mk (p := (LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) v) =
        fun j => Ideal.Quotient.mk J ((normalOriginalSourceBaseChange A B f l t P e v).2 j) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
    ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
  intro v
  rfl

def normalTensorEnlargedQuotientBasis :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
    Module.Basis t (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))))) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
    ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
  exact (Pi.basisFun (B ⧸ J) t).map
    (normalTensorEnlargedQuotientCoordinates A B f I J l t P Q e hQ hIJ).symm

theorem normalTensorEnlargedQuotient_finite_free :
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
      ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
    Module.Finite (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))))) ∧
      Module.Free (B ⧸ J) ((ringHomTensorCarrier A B f P) ⧸ ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P))))) := by
  letI := ringHomTensorAddCommGroup A B f Q
  letI := ringHomTensorAddCommGroup A B f P
  letI := ringHomTensorTargetModule A B f Q
  letI := ringHomTensorTargetModule A B f P
  letI := originalSubmoduleQuotientModule B (ringHomTensorCarrier A B f P) J
    ((LinearMap.range (ringHomTensorMap A B f Q P Q.subtype) ⊔ J • (⊤ : Submodule B (ringHomTensorCarrier A B f P)))) le_sup_right
  exact ⟨Module.Finite.of_basis (normalTensorEnlargedQuotientBasis A B f I J l t P Q e hQ hIJ),
    Module.Free.of_basis (normalTensorEnlargedQuotientBasis A B f I J l t P Q e hQ hIJ)⟩

end VasiuICM
set_option pp.universes true
#check @VasiuICM.normalTensorEnlargedQuotientEquiv
#print axioms VasiuICM.normalTensorEnlargedQuotientEquiv
#check @VasiuICM.normalTensorEnlargedQuotientResidueEquiv
#print axioms VasiuICM.normalTensorEnlargedQuotientResidueEquiv
#check @VasiuICM.normalTensorEnlargedQuotientCoordinates
#print axioms VasiuICM.normalTensorEnlargedQuotientCoordinates
#check @VasiuICM.normalTensorEnlargedQuotientCoordinates_mk
#print axioms VasiuICM.normalTensorEnlargedQuotientCoordinates_mk
#check @VasiuICM.normalTensorEnlargedQuotientBasis
#print axioms VasiuICM.normalTensorEnlargedQuotientBasis
#check @VasiuICM.normalTensorEnlargedQuotient_finite_free
#print axioms VasiuICM.normalTensorEnlargedQuotient_finite_free
