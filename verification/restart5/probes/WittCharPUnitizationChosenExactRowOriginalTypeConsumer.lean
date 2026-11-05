import RequestProject.Reuse.WittCharPUnitizationChosenExactRow
noncomputable section
open TensorProduct
open VasiuICM
namespace WittCharPUnitizationChosenExactRowOriginalConsumer
universe uA uk uX uY uZ uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance charXChosenExactRowResult : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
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
local instance charYChosenExactRowResult : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
local instance charKChosenExactRowResult : CharP (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) p := VasiuNilpotentSplitTest.characteristic A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) p
variable (Z : Type uZ) [NonUnitalCommRing Z] [Module A Z]
  [IsScalarTower A Z Z] [SMulCommClass A Z Z]
  (hNZ : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Z))^d = ⊥)
  (i : Z →ₙₐ[A] X) (hex : Set.range i = {x | φ x = 0})
local instance charZChosenExactRowResult : CharP (Unitization A Z) p := VasiuNilpotentSplitTest.characteristic A Z p
variable (hi : Function.Injective i)

include hact hD hNY hi hex in
theorem wittCharPUnitizationChosenExactRow_injective_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  Function.Injective (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn Z hNZ P Q hIP D F hact hD X hNX i hproj) := by
  exact VasiuICM.wittCharPUnitizationChosenExactRow_injective p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ Z hNZ i hex hi

variable (hφ : Function.Surjective φ)

include hact hD hi hφ hex in
theorem wittCharPUnitizationChosenExactRow_range_kernel_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn Z hNZ P Q hIP D F hact hD X hNX i hproj).range = (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ hproj).ker := by
  exact VasiuICM.wittCharPUnitizationChosenExactRow_range_kernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ Z hNZ i hex hi hφ

end WittCharPUnitizationChosenExactRowOriginalConsumer
