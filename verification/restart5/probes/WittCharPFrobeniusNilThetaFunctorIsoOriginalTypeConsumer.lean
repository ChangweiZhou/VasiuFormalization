import RequestProject.Reuse.WittCharPFrobeniusNilThetaFunctorIso
set_option pp.universes true
noncomputable section
open TensorProduct CategoryTheory
namespace VasiuICM
universe uA uK uX uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)

include hact hD in
def consume_wittCharPFrobeniusNilThetaFunctorIso :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let _opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  (VasiuFrobeniusNilTest.twistFunctor.{uA,uX} A p ⋙ wittCharPAugmentationNilFunctor.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj) ≅ (wittCharPAugmentationNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right _opσ.2 _opσ.1 _specσ.2.2.1 _specσ.2.2.2 _hpσ) := wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD

include hact hD in
def consume_wittCharPFrobeniusNilThetaFunctorIso_hom_app :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let _opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  ∀ (X : AugmentationNilAlgebra.{uA,uX} A) (z : (VasiuFrobeniusNilTest.twistFunctor.{uA,uX} A p ⋙ wittCharPAugmentationNilFunctor.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).obj X), ((wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom.app X).hom z = (wittCharPFrobeniusNilThetaChosenCokernelEquiv p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD hproj) z := wittCharPFrobeniusNilThetaFunctorIso_hom_app.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD

include hact hD in
def consume_wittCharPFrobeniusNilThetaFunctorIso_inv_app :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let _opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  ∀ (X : AugmentationNilAlgebra.{uA,uX} A) (z : (wittCharPAugmentationNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right _opσ.2 _opσ.1 _specσ.2.2.1 _specσ.2.2.2 _hpσ).obj X), ((wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv.app X).hom z = (wittCharPFrobeniusNilThetaChosenCokernelEquiv p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD hproj).symm z := wittCharPFrobeniusNilThetaFunctorIso_inv_app.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD

include hact hD in
def consume_thetaNatIso_reconstruct :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let _opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  (VasiuFrobeniusNilTest.twistFunctor.{uA,uX} A p ⋙ wittCharPAugmentationNilFunctor.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj) ≅ (wittCharPAugmentationNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right _opσ.2 _opσ.1 _specσ.2.2.1 _specσ.2.2.2 _hpσ) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let _opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  exact {
    hom := (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom
    inv := (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv
    hom_inv_id := (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom_inv_id
    inv_hom_id := (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv_hom_id }

include hact hD in
def consume_thetaNatIso_hom_naturality :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let _opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  ∀ (X Y : AugmentationNilAlgebra.{uA,uX} A) (φ : X ⟶ Y),
    (VasiuFrobeniusNilTest.twistFunctor.{uA,uX} A p ⋙ wittCharPAugmentationNilFunctor.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).map φ ≫ (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom.app Y = (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom.app X ≫ (wittCharPAugmentationNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right _opσ.2 _opσ.1 _specσ.2.2.1 _specσ.2.2.2 _hpσ).map φ := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let _opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  intro _ _ _ X Y φ
  exact (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom.naturality φ

include hact hD in
def consume_thetaNatIso_inv_naturality :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let _opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  ∀ (X Y : AugmentationNilAlgebra.{uA,uX} A) (φ : X ⟶ Y),
    (wittCharPAugmentationNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right _opσ.2 _opσ.1 _specσ.2.2.1 _specσ.2.2.2 _hpσ).map φ ≫ (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv.app Y = (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv.app X ≫ (VasiuFrobeniusNilTest.twistFunctor.{uA,uX} A p ⋙ wittCharPAugmentationNilFunctor.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).map φ := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let _opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  intro _ _ _ X Y φ
  exact (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv.naturality φ

include hact hD in
def consume_thetaNatIso_hom_inv_id :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let _opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom ≫ (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv = 𝟙 (VasiuFrobeniusNilTest.twistFunctor.{uA,uX} A p ⋙ wittCharPAugmentationNilFunctor.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let _opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  exact (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom_inv_id

include hact hD in
def consume_thetaNatIso_inv_hom_id :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let _opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv ≫ (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom = 𝟙 (wittCharPAugmentationNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right _opσ.2 _opσ.1 _specσ.2.2.1 _specσ.2.2.2 _hpσ) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let _opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let _hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  exact (wittCharPFrobeniusNilThetaFunctorIso.{uA,uK,uX,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv_hom_id

end VasiuICM
