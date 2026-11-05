import RequestProject.Reuse.WittCharPUnitizationChosenKernelFactorization
import RequestProject.Reuse.NilpotentSplitTestExactKernelIso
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
local instance charXChosenExactRow : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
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
local instance charYChosenExactRow : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
local instance charKChosenExactRow : CharP (Unitization A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) p := VasiuNilpotentSplitTest.characteristic A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) p
variable (Z : Type uZ) [NonUnitalCommRing Z] [Module A Z]
  [IsScalarTower A Z Z] [SMulCommClass A Z Z]
  (hNZ : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Z))^d = ⊥)
  (i : Z →ₙₐ[A] X) (hex : Set.range i = {x | φ x = 0})
local instance charZChosenExactRow : CharP (Unitization A Z) p := VasiuNilpotentSplitTest.characteristic A Z p
include hact hD in
theorem wittCharPUnitizationChosenExactRow_factorization :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let CZ := (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn Z hNZ P Q hIP D F hact hD hproj);
  let CK := (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) (⟨(Classical.choose hNX), (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX))⟩ : ∃ j : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))^j = ⊥) P Q hIP D F hact hD hproj);
  let CX := (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj);
  let restriction : CZ → CK := (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn Z hNZ P Q hIP D F hact hD (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) (⟨(Classical.choose hNX), (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX))⟩ : ∃ j : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))^j = ⊥) (VasiuNilpotentSplitTest.exactKernelRestriction A Z X Y i φ hex) hproj);
  let subtypeMap : CK → CX := (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) (⟨(Classical.choose hNX), (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX))⟩ : ∃ j : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))^j = ⊥) P Q hIP D F hact hD X hNX (NonUnitalSubalgebraClass.subtype (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) hproj);
  let actual : CZ → CX := (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn Z hNZ P Q hIP D F hact hD X hNX i hproj);
  ∀ z, subtypeMap (restriction z) = actual z := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj CZ CK CX restriction subtypeMap actual z
  have hc := wittCharPUnitizationChosenCokernelMap_comp p A k ρ hρ n hn Z hNZ P Q hIP D F hact hD (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ) (⟨(Classical.choose hNX), (VasiuNilpotentSplitTest.kernel_augmentation_pow_eq_bot A X Y φ (Classical.choose hNX) (Classical.choose_spec hNX))⟩ : ∃ j : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)))^j = ⊥) (VasiuNilpotentSplitTest.exactKernelRestriction A Z X Y i φ hex) X hNX (NonUnitalSubalgebraClass.subtype (VasiuNilpotentSplitTest.kernelAlgebra A X Y φ)) hproj z
  exact hc.trans (congrArg (fun t : Z →ₙₐ[A] X =>
    (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn Z hNZ P Q hIP D F hact hD X hNX t hproj) z)
    (VasiuNilpotentSplitTest.subtype_comp_exactKernelRestriction A Z X Y i φ hex))

end VasiuICM
