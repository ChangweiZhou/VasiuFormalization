import RequestProject.Reuse.WittCharPRestrictedDividedFrobenius
import RequestProject.Reuse.WittCharPUnitizationTest
import RequestProject.Reuse.NilpotentSplitTestKernelNilpotent
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uX uY uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance charXKernelHodgeCoeff : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (e : ℕ) (he : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^e = ⊥)
  (φ : X →ₙₐ[A] Y)
local instance charYKernelHodgeCoeff : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
local instance charKKernelHodgeCoeff : CharP (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) p := VasiuNilpotentSplitTest.characteristic A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) p

theorem wittCharPUnitizationKernelRestricted_scalar_square : (wittCharPRestrictedMap p (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) k (Unitization A X) k (VasiuNilpotentSplitTest.residue A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ hρ) (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ n d hn (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ d hd)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.kernelMap A X Y φ) (RingHom.id k) (VasiuNilpotentSplitTest.map_residue A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) X (NonUnitalSubalgebraClass.subtype (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) k ρ)).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ n d hn (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ d hd)) (VasiuNilpotentSplitTest.sectionMap A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) (RingHom.id k) (unitization_section_residue A k (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ)) = (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)) := by
  apply RingHom.ext
  intro z
  apply Subtype.ext
  apply WittVector.ext
  intro i
  change (VasiuNilpotentSplitTest.kernelMap A X Y φ) ((VasiuNilpotentSplitTest.sectionMap A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) ((z : WittVector p A).coeff i)) = (VasiuNilpotentSplitTest.sectionMap A X) ((z : WittVector p A).coeff i)
  exact congrArg (fun u : A →+* (Unitization A X) => u ((z : WittVector p A).coeff i))
    (VasiuNilpotentSplitTest.map_section A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) X (NonUnitalSubalgebraClass.subtype (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))

theorem wittCharPUnitizationKernelRestricted_constant_square : (wittCharPRestrictedConstantCoeff p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).comp (wittCharPRestrictedMap p (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) k (Unitization A X) k (VasiuNilpotentSplitTest.residue A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ hρ) (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ n d hn (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ d hd)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.kernelMap A X Y φ) (RingHom.id k) (VasiuNilpotentSplitTest.map_residue A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) X (NonUnitalSubalgebraClass.subtype (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) k ρ)) = (VasiuNilpotentSplitTest.kernelMap A X Y φ).comp (wittCharPRestrictedConstantCoeff p (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) k (VasiuNilpotentSplitTest.residue A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ n d hn (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ d hd))) := by
  apply RingHom.ext
  intro z
  rfl

theorem wittCharPUnitizationKernelRestricted_kernel_le : (RingHom.ker (wittCharPRestrictedMap p (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) k A k (VasiuNilpotentSplitTest.residue A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ hρ) ρ hρ (n*d) n (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ n d hn (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ d hd)) hn (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) (RingHom.id k) (unitization_augmentation_residue A k (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ))) ≤ Ideal.comap (wittCharPRestrictedMap p (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) k (Unitization A X) k (VasiuNilpotentSplitTest.residue A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ hρ) (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) ρ n d hn (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ d hd)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.kernelMap A X Y φ) (RingHom.id k) (VasiuNilpotentSplitTest.map_residue A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) X (NonUnitalSubalgebraClass.subtype (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) k ρ)) (RingHom.ker (wittCharPRestrictedMap p (Unitization A X) k (Unitization A Y) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*d) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.map A X Y φ) (RingHom.id k) (VasiuNilpotentSplitTest.map_residue A X Y φ k ρ))) := by
  intro z hz
  apply Subtype.ext
  apply WittVector.ext
  intro i
  have hi := congrArg (fun w : (wittCharPRestrictedSubring p A k ρ hρ n hn) => (w : WittVector p A).coeff i) hz
  change (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) ((z : WittVector p (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ))).coeff i) = (0 : WittVector p A).coeff i at hi
  rw [WittVector.zero_coeff] at hi
  change (VasiuNilpotentSplitTest.map A X Y φ) ((VasiuNilpotentSplitTest.kernelMap A X Y φ) ((z : WittVector p (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ))).coeff i)) = (0 : WittVector p (Unitization A Y)).coeff i
  rw [WittVector.zero_coeff]
  exact VasiuNilpotentSplitTest.kernelMap_augmentation_mem A X Y φ _ hi

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPUnitizationKernelRestricted_scalar_square
#print axioms VasiuICM.wittCharPUnitizationKernelRestricted_scalar_square
#check @VasiuICM.wittCharPUnitizationKernelRestricted_constant_square
#print axioms VasiuICM.wittCharPUnitizationKernelRestricted_constant_square
#check @VasiuICM.wittCharPUnitizationKernelRestricted_kernel_le
#print axioms VasiuICM.wittCharPUnitizationKernelRestricted_kernel_le
