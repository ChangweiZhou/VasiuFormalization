import RequestProject.Reuse.WittCharPUnitizationChosenWindowCokernelMap
import RequestProject.Reuse.WittCharPUnitizationRelativeWindowCokernelNaturality
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uX uY uP uP2
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance WittCharPUnitizationChosenWindowCokernelNaturalityCharX : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)

variable (P2 : Type uP2) [AddCommGroup P2] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P2]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P2] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P2]
  (Q2 : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2) (hIP2 : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2) ≤ Q2)
  (D2 : Q2 →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P2) (F2 : P2 →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P2)
  (hact2 : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P2) (q : Q2), (q:P2) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D2 q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F2 v)
  (hD2 : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D2) = ⊤)

variable (a : P →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P2) (ha : ∀ q : Q, a (q:P) ∈ Q2)
  (haF : ∀ v, a (F v) = F2 (a v))
  (haD : ∀ q : Q, a (D q) = D2 ⟨a (q:P), ha q⟩)

variable (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (hNY : ∃ e : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^e = ⊥)
  (φ : X →ₙₐ[A] Y)
local instance WittCharPUnitizationChosenWindowCokernelNaturalityCharY : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
include hact hD hact2 hD2 haF haD in
theorem wittCharPUnitizationChosenWindowCokernelMap_natural :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q2 hIP2
  ∀ (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) (hproj2 : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P2 ⧸ Q2)),
  ∀ z : (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj), (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P2 Q2 hIP2 D2 F2 hact2 hD2 Y hNY φ hproj2) ((wittCharPUnitizationChosenWindowCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 a ha haF haD hproj hproj2) z) = (wittCharPUnitizationChosenWindowCokernelMap p A k ρ hρ n hn Y hNY P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 a ha haF haD hproj hproj2) ((wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ hproj) z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q2 hIP2
  intro hproj hproj2
  exact wittCharPUnitizationRelativeWindowCokernelMap_natural p A k ρ hρ n hn X (Classical.choose hNX) (Classical.choose_spec hNX) P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 a ha haF haD Y (Classical.choose hNY) (Classical.choose_spec hNY) φ hproj hproj2
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPUnitizationChosenWindowCokernelMap_natural
#print axioms VasiuICM.wittCharPUnitizationChosenWindowCokernelMap_natural
