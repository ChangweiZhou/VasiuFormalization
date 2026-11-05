import RequestProject.Reuse.WittCharPUnitizationRelativeHodgeCoordinates
noncomputable section
namespace VasiuICM
namespace WittCharPUnitizationRelativeHodgeCoordinatesConsumer
open TensorProduct
universe uA uK uX uP uL uT
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
variable (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
  (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P)
local instance unitizationCoordConsumerCharX : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (ιL : Type uL) (ιT : Type uT) [Fintype ιL] [Fintype ιT]
  (e : ((ιL → (wittCharPRestrictedSubring p A k ρ hρ n hn)) × (ιT → (wittCharPRestrictedSubring p A k ρ hρ n hn))) ≃ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) ιL ιT))

include hQ in
example :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype.comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  ∀ w : (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P, w ∈ (wittCharPUnitizationRelativeHodge p A k ρ hρ n hn X d hd P Q) ↔
    ∀ a : ιT, ((normalCoefficientTensorEquiv (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ιL ιT P e w).2 a : WittVector p (Unitization A X)).coeff 0 = 0 := by
  exact wittCharPUnitizationRelativeHodge_coordinates p A k ρ hρ n hn X d hd P Q ιL ιT e hQ
end WittCharPUnitizationRelativeHodgeCoordinatesConsumer
end VasiuICM
