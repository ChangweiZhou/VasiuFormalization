import RequestProject.Reuse.WittCharPUnitizationRelativeHodgeCoordinates
import RequestProject.Reuse.WittCharPFrobeniusNilThetaTensorEquiv
import RequestProject.Reuse.WittCharPFrobeniusNilThetaZeroHead
import RequestProject.Reuse.WittCharPUnitizationRelativeHodgeObject
import RequestProject.Reuse.WittCharPOriginalIdealHodgeInduction
import RequestProject.Reuse.WittCharPRestrictedFrobeniusTestMap
import RequestProject.Reuse.ModuleCoefficientHodgeCoordinates
import RequestProject.Reuse.RingHomCoefficientTensorCoordinates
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
local instance thetaHodgeCharX : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
local instance thetaHodgeCharTw : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p X) p

include hIP in
theorem wittCharPFrobeniusNilThetaTensorEquiv_hodge_mem_iff :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  (_hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((wittCharPRestrictedSubring p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) k (VasiuNilpotentSplitTest.residue A (VasiuFrobeniusNilTest.Carrier A p X) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuFrobeniusNilTest.Carrier A p X) ρ hρ) (n*(d+1)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuFrobeniusNilTest.Carrier A p X) ρ n (d+1) hn (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p X d hd))).subtype.comp (wittCharPRestrictedMap p A k (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuFrobeniusNilTest.Carrier A p X) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuFrobeniusNilTest.Carrier A p X) ρ hρ) n (n*(d+1)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuFrobeniusNilTest.Carrier A p X) ρ n (d+1) hn (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p X d hd)) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.id k) (unitization_section_residue A k (VasiuFrobeniusNilTest.Carrier A p X) ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype.comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  ∀ z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P, (wittCharPFrobeniusNilThetaTensorEquiv p A k ρ hρ n hn X d hd P) z ∈ (wittCharPUnitizationRelativeHodge p A k ρ hρ n hn X d hd (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P)))) ↔ z ∈ (wittCharPUnitizationRelativeHodge p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p X) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p X d hd) P Q) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((wittCharPRestrictedSubring p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) k (VasiuNilpotentSplitTest.residue A (VasiuFrobeniusNilTest.Carrier A p X) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuFrobeniusNilTest.Carrier A p X) ρ hρ) (n*(d+1)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuFrobeniusNilTest.Carrier A p X) ρ n (d+1) hn (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p X d hd))).subtype.comp (wittCharPRestrictedMap p A k (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuFrobeniusNilTest.Carrier A p X) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuFrobeniusNilTest.Carrier A p X) ρ hρ) n (n*(d+1)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuFrobeniusNilTest.Carrier A p X) ρ n (d+1) hn (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p X d hd)) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.id k) (unitization_section_residue A k (VasiuFrobeniusNilTest.Carrier A p X) ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype.comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  intro z
  letI : IsLocalRing (wittCharPRestrictedSubring p A k ρ hρ n hn) := wittCharPRestricted_isLocalRing p A k ρ hρ n hn
  have hI : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) ≤ Ring.jacobson (wittCharPRestrictedSubring p A k ρ hρ n hn) := le_trans le_sup_left (wittCharPRestricted_kernel_prime_le_jacobson p A k ρ hρ n hn)
  obtain ⟨r, s, e, he⟩ := originalWeakHodge_exists_normalCoordinates (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) hI Q hIP hproj
  have hσI : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) ≤ Ideal.comap (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) := by
    intro c hc
    have hm := ((wittCharPRestrictedIdealMap p A k A k ρ hρ ρ hρ n n hn hn (_root_.frobenius A p) (_root_.frobenius k p) (wittCharPFrobenius_residue_square p A k ρ)) ⟨c,hc⟩).property
    rwa [wittCharPRestrictedFrobeniusIdealMap_coe] at hm
  let cσ := normalOriginalSourceBaseChange (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (Fin r) (Fin s) P e
  have hQσ : (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))).comap cσ.symm.toLinearMap = LinearMap.range (idealNormalInclusion (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (Fin r) (Fin s)) := by
    have him := normalTensorEnlargedHodge_native (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (Fin r) (Fin s) P Q e he hσI
    ext v
    change cσ.symm v ∈ (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) ↔ _
    rw [← him]
    constructor
    · intro hv
      exact Submodule.mem_map.mpr ⟨cσ.symm v, hv, cσ.apply_symm_apply v⟩
    · intro hv
      obtain ⟨w, hw, heq⟩ := Submodule.mem_map.mp hv
      have hwv : w = cσ.symm v := cσ.injective (heq.trans (cσ.apply_symm_apply v).symm)
      exact hwv ▸ hw
  have memsrc := wittCharPUnitizationRelativeHodge_coordinates p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p X) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p X d hd) P Q (Fin r) (Fin s) e he
  have memtgt := wittCharPUnitizationRelativeHodge_coordinates p A k ρ hρ n hn X d hd (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) (Fin r) (Fin s) cσ.symm hQσ
  rw [memtgt, memsrc]
  have hc := ringHomCoefficientTensorEquiv_coordinates (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p (Unitization A X)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn)
    ((WittVector.map (p := p) (VasiuNilpotentSplitTest.sectionMap A X)).comp (wittCharPRestrictedSubring p A k ρ hρ n hn).subtype)
    (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (Fin r) (Fin s) P e (wittCharPFrobeniusNilThetaLinearEquiv p A k ρ hρ n hn X d hd) z
  change normalCoefficientTensorEquiv (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (Fin r) (Fin s) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) cσ.symm ((wittCharPFrobeniusNilThetaTensorEquiv p A k ρ hρ n hn X d hd P) z) = _ at hc
  rw [hc]
  exact forall_congr' (fun a => wittCharPFrobeniusNilThetaLinearEquiv_coeff_zero_iff p A k ρ hρ n hn X d hd _)

end VasiuICM
