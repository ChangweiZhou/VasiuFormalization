import RequestProject.Reuse.WittCharPUnitizationChosenCokernel
import RequestProject.Reuse.WittCharPUnitizationCokernelBoundEquiv
import RequestProject.Reuse.NilpotentSplitTestKernelNilpotent
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uX uY uZ uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance charXChosenKernelSequence : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)


variable (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (hNY : ∃ e : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^e = ⊥)
  (φ : X →ₙₐ[A] Y)
local instance charYChosenKernelSequence : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
local instance charKChosenKernelSequence : CharP (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) p := VasiuNilpotentSplitTest.characteristic A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) p

include hact hD in
theorem wittCharPUnitizationChosenKernelMap_factorization :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let CK := (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) (⟨(Classical.choose hNX), (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX))⟩ : ∃ j : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))^j = ⊥) P Q hIP D F hact hD hproj);
  let BK := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) (Classical.choose hNX) (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX)) P Q hIP D F hact hD hproj);
  let CX := (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj);
  let changeBound : CK ≃+ BK := (wittCharPUnitizationCokernelBoundEquiv p A k ρ hρ n hn (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) (Classical.choose (⟨(Classical.choose hNX), (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX))⟩ : ∃ j : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))^j = ⊥)) (Classical.choose_spec (⟨(Classical.choose hNX), (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX))⟩ : ∃ j : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))^j = ⊥)) P Q hIP D F hact hD (Classical.choose hNX) (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX)) hproj);
  let bounded : BK →+ CX := (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) (Classical.choose hNX) (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX)) P Q hIP D F hact hD X (Classical.choose hNX) (Classical.choose_spec hNX) (NonUnitalSubalgebraClass.subtype (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) hproj);
  let actual : CK →+ CX := (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) (⟨(Classical.choose hNX), (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX))⟩ : ∃ j : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))^j = ⊥) P Q hIP D F hact hD X hNX (NonUnitalSubalgebraClass.subtype (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) hproj);
  ∀ z, bounded (changeBound z) = actual z := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj CK BK CX changeBound bounded actual z
  exact wittCharPUnitizationRelativeCokernelMap_comp p A k ρ hρ n hn (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) (Classical.choose (⟨(Classical.choose hNX), (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX))⟩ : ∃ j : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))^j = ⊥)) (Classical.choose_spec (⟨(Classical.choose hNX), (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX))⟩ : ∃ j : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))^j = ⊥)) P Q hIP D F hact hD (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) (Classical.choose hNX) (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX)) (NonUnitalAlgHom.id A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) X (Classical.choose hNX) (Classical.choose_spec hNX) (NonUnitalSubalgebraClass.subtype (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) hproj z

end VasiuICM
