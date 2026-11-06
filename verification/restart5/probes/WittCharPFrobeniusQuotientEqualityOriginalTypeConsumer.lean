import RequestProject.Reuse.WittCharPFrobeniusQuotientEquality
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
variable (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
  (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)
local instance WittCharPFrobeniusQuotientEqualityConsumerCharX : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
local instance WittCharPFrobeniusQuotientEqualityConsumerCharTw : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p X) p

include hact hD in
def consume_wittCharPFrobeniusQuotientMaps_equal :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((wittCharPRestrictedSubring p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) k (VasiuNilpotentSplitTest.residue A (VasiuFrobeniusNilTest.Carrier A p X) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuFrobeniusNilTest.Carrier A p X) ρ hρ) (n*(d+1)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuFrobeniusNilTest.Carrier A p X) ρ n (d+1) hn (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p X d hd))).subtype.comp (wittCharPRestrictedMap p A k (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuFrobeniusNilTest.Carrier A p X) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuFrobeniusNilTest.Carrier A p X) ρ hρ) n (n*(d+1)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuFrobeniusNilTest.Carrier A p X) ρ n (d+1) hn (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p X d hd)) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.id k) (unitization_section_residue A k (VasiuFrobeniusNilTest.Carrier A p X) ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype.comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  (wittCharPFrobeniusQuotientTestMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) = (wittCharPFrobeniusQuotientWindowMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) := wittCharPFrobeniusQuotientMaps_equal p A k ρ hρ n hn X d hd P Q hIP D F hact hD

include hact hD in
def consume_wittCharPFrobeniusQuotientMaps_equal_apply :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((wittCharPRestrictedSubring p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) k (VasiuNilpotentSplitTest.residue A (VasiuFrobeniusNilTest.Carrier A p X) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuFrobeniusNilTest.Carrier A p X) ρ hρ) (n*(d+1)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuFrobeniusNilTest.Carrier A p X) ρ n (d+1) hn (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p X d hd))).subtype.comp (wittCharPRestrictedMap p A k (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuFrobeniusNilTest.Carrier A p X) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuFrobeniusNilTest.Carrier A p X) ρ hρ) n (n*(d+1)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuFrobeniusNilTest.Carrier A p X) ρ n (d+1) hn (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p X d hd)) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.id k) (unitization_section_residue A k (VasiuFrobeniusNilTest.Carrier A p X) ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype.comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := ringHomTensor_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensor_projective (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) le_sup_right
  let opσ := (wittCharPOriginalRestrictedFrobeniusOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let specσ := (wittCharPOriginalRestrictedFrobeniusOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj)
  let hpσ := (wittCharPOriginalRestrictedFrobenius_quotient_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj).2
  ∀ z : (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj), (wittCharPFrobeniusQuotientTestMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) z = (wittCharPFrobeniusQuotientWindowMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) z := wittCharPFrobeniusQuotientMaps_equal_apply p A k ρ hρ n hn X d hd P Q hIP D F hact hD

end VasiuICM
