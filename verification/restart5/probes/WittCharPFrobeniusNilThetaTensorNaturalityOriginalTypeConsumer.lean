import RequestProject.Reuse.WittCharPFrobeniusNilThetaTensorNaturality
noncomputable section
namespace VasiuICM
namespace ThetaTensorNaturalConsumer
open TensorProduct
universe uA uK uX uY uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
  (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (e : ℕ) (he : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^e = ⊥)
  (φ : X →ₙₐ[A] Y)
  (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
local instance thetaTensorNaturalConsumerCharX : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
local instance thetaTensorNaturalConsumerCharY : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
local instance thetaTensorNaturalConsumerCharTwX : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p X) p
local instance thetaTensorNaturalConsumerCharTwY : CharP (Unitization A (VasiuFrobeniusNilTest.Carrier A p Y)) p := VasiuNilpotentSplitTest.characteristic A (VasiuFrobeniusNilTest.Carrier A p Y) p

example :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ((wittCharPRestrictedSubring p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) k (VasiuNilpotentSplitTest.residue A (VasiuFrobeniusNilTest.Carrier A p X) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuFrobeniusNilTest.Carrier A p X) ρ hρ) (n*(d+1)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuFrobeniusNilTest.Carrier A p X) ρ n (d+1) hn (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p X d hd))).subtype.comp (wittCharPRestrictedMap p A k (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuFrobeniusNilTest.Carrier A p X) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuFrobeniusNilTest.Carrier A p X) ρ hρ) n (n*(d+1)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuFrobeniusNilTest.Carrier A p X) ρ n (d+1) hn (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p X d hd)) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.id k) (unitization_section_residue A k (VasiuFrobeniusNilTest.Carrier A p X) ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p Y)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p Y)))) ((wittCharPRestrictedSubring p (Unitization A (VasiuFrobeniusNilTest.Carrier A p Y)) k (VasiuNilpotentSplitTest.residue A (VasiuFrobeniusNilTest.Carrier A p Y) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuFrobeniusNilTest.Carrier A p Y) ρ hρ) (n*(e+1)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuFrobeniusNilTest.Carrier A p Y) ρ n (e+1) hn (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p Y e he))).subtype.comp (wittCharPRestrictedMap p A k (Unitization A (VasiuFrobeniusNilTest.Carrier A p Y)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuFrobeniusNilTest.Carrier A p Y) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuFrobeniusNilTest.Carrier A p Y) ρ hρ) n (n*(e+1)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuFrobeniusNilTest.Carrier A p Y) ρ n (e+1) hn (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p Y e he)) (VasiuNilpotentSplitTest.sectionMap A (VasiuFrobeniusNilTest.Carrier A p Y)) (RingHom.id k) (unitization_section_residue A k (VasiuFrobeniusNilTest.Carrier A p Y) ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype.comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) ((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype.comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)))
  ∀ z : (wittRestrictedIdeal p (Unitization A (VasiuFrobeniusNilTest.Carrier A p X)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuFrobeniusNilTest.Carrier A p X)))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P, (wittCharPFrobeniusNilThetaTensorEquiv p A k ρ hρ n hn Y e he P) ((wittCharPUnitizationRelativeTensorMap p A k ρ hρ n hn (VasiuFrobeniusNilTest.Carrier A p X) (d+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p X d hd) P (VasiuFrobeniusNilTest.Carrier A p Y) (e+1) (VasiuFrobeniusNilTest.augmentation_pow_succ_eq_bot A p Y e he) (VasiuFrobeniusNilTest.twistHom A p X Y φ)) z) = (wittCharPUnitizationRelativeTensorMap p A k ρ hρ n hn X d hd (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) Y e he φ) ((wittCharPFrobeniusNilThetaTensorEquiv p A k ρ hρ n hn X d hd P) z) := by
  exact wittCharPFrobeniusNilThetaTensorEquiv_natural p A k ρ hρ n hn X d hd Y e he φ P
end ThetaTensorNaturalConsumer
end VasiuICM
