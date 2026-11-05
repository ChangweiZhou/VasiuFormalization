import RequestProject.Reuse.WittCharPUnitizationChosenKernelSequence
noncomputable section
open TensorProduct
open VasiuICM
namespace WittCharPUnitizationChosenKernelSequenceOriginalConsumer
universe uA uk uX uY uZ uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance charXChosenKernelSequenceResult : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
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
local instance charYChosenKernelSequenceResult : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
local instance charKChosenKernelSequenceResult : CharP (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) p := VasiuNilpotentSplitTest.characteristic A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) p

include hact hD hNY in
theorem wittCharPUnitizationChosenKernelMap_injective_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  Function.Injective (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) (⟨(Classical.choose hNX), (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX))⟩ : ∃ j : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))^j = ⊥) P Q hIP D F hact hD X hNX (NonUnitalSubalgebraClass.subtype (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) hproj) := by
  exact VasiuICM.wittCharPUnitizationChosenKernelMap_injective p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ

variable (hφ : Function.Surjective φ)

include hact hD hφ in
theorem wittCharPUnitizationChosenKernelMap_range_kernel_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) (⟨(Classical.choose hNX), (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX))⟩ : ∃ j : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))^j = ⊥) P Q hIP D F hact hD X hNX (NonUnitalSubalgebraClass.subtype (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) hproj).range = (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ hproj).ker := by
  exact VasiuICM.wittCharPUnitizationChosenKernelMap_range_kernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ hφ

include hact hD hφ in
theorem wittCharPUnitizationChosenKernelMap_surjective_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  Function.Surjective (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ hproj) := by
  exact VasiuICM.wittCharPUnitizationChosenKernelMap_surjective p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ hφ

end WittCharPUnitizationChosenKernelSequenceOriginalConsumer
