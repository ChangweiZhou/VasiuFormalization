import RequestProject.Reuse.WittCharPFrobeniusChosenQuotientEquality
set_option pp.universes true
noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uK uX uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
variable (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
  (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)
local instance frobeniusChosenEqualityConsumerCharX : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
local instance frobeniusChosenEqualityConsumerCharTw : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p X) p

include hact hD in
def consume_wittCharPFrobeniusChosenQuotientMaps_equal_apply :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  ∀ z : (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj), (wittCharPFrobeniusNilThetaChosenCokernelEquiv p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj) ((wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD (VasiuFrobeniusNilTest.Carrier A p X) (VasiuFrobeniusNilTest.augmentation_nilpotent A p X hNX) (VasiuFrobeniusNilTest.frobeniusHom A p X) hproj) z) = (wittCharPUnitizationChosenWindowCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right opσ.2 opσ.1 specσ.2.2.1 specσ.2.2.2 (wittCharPOriginalRestrictedVerschiebung p A k ρ hρ n hn P Q hIP D F hact hD hproj) (fun q : Q => wittCharPOriginalRestrictedVerschiebung_mem_frobeniusHodge p A k ρ hρ n hn P Q hIP D F hact hD hproj (q : P)) (fun x => (wittCharPOriginalRestrictedFrobeniusBaseChange_frobenius_square p A k ρ hρ n hn P Q hIP D F hact hD hproj x).symm) (fun q => (wittCharPOriginalRestrictedFrobeniusBaseChange_divided_square p A k ρ hρ n hn P Q hIP D F hact hD hproj q).symm) hproj hpσ) z := wittCharPFrobeniusChosenQuotientMaps_equal_apply p A k ρ hρ n hn X hNX P Q hIP D F hact hD

include hact hD in
def consume_wittCharPFrobeniusChosenQuotientMaps_equal :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  (wittCharPFrobeniusNilThetaChosenCokernelEquiv p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj).toAddMonoidHom.comp (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD (VasiuFrobeniusNilTest.Carrier A p X) (VasiuFrobeniusNilTest.augmentation_nilpotent A p X hNX) (VasiuFrobeniusNilTest.frobeniusHom A p X) hproj) = (wittCharPUnitizationChosenWindowCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right opσ.2 opσ.1 specσ.2.2.1 specσ.2.2.2 (wittCharPOriginalRestrictedVerschiebung p A k ρ hρ n hn P Q hIP D F hact hD hproj) (fun q : Q => wittCharPOriginalRestrictedVerschiebung_mem_frobeniusHodge p A k ρ hρ n hn P Q hIP D F hact hD hproj (q : P)) (fun x => (wittCharPOriginalRestrictedFrobeniusBaseChange_frobenius_square p A k ρ hρ n hn P Q hIP D F hact hD hproj x).symm) (fun q => (wittCharPOriginalRestrictedFrobeniusBaseChange_divided_square p A k ρ hρ n hn P Q hIP D F hact hD hproj q).symm) hproj hpσ) := wittCharPFrobeniusChosenQuotientMaps_equal p A k ρ hρ n hn X hNX P Q hIP D F hact hD

end VasiuICM
