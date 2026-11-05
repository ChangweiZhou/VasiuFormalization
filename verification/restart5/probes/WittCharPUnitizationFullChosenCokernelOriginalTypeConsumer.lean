import RequestProject.Reuse.WittCharPUnitizationFullChosenCokernel
noncomputable section
open TensorProduct CategoryTheory
namespace VasiuICM
namespace WittCharPUnitizationFullChosenCokernelOriginalConsumer
universe uA uk uX uY uZ uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance charXFullChosenCokernel : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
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
local instance charYFullChosenCokernel : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p

include hact hD in
abbrev wittCharPUnitizationFullChosenCokernel_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  Type (max uA uX uP) := by
  exact VasiuICM.wittCharPUnitizationFullChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD

include hact hD in
def wittCharPUnitizationFullChosenCokernelMap_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPUnitizationFullChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj) →+ (wittCharPUnitizationFullChosenCokernel p A k ρ hρ n hn Y hNY P Q hIP D F hact hD hproj) := by
  exact VasiuICM.wittCharPUnitizationFullChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ

include hact hD in
def wittCharPUnitizationFullChosenCokernelEquiv_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj) ≃+ (wittCharPUnitizationFullChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj) := by
  exact VasiuICM.wittCharPUnitizationFullChosenCokernelEquiv p A k ρ hρ n hn X hNX P Q hIP D F hact hD

include hact hD in
theorem wittCharPUnitizationFullChosenCokernelEquiv_natural_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let GX := (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj);
  let GXF := (wittCharPUnitizationFullChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj);
  let GY := (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn Y hNY P Q hIP D F hact hD hproj);
  let GYF := (wittCharPUnitizationFullChosenCokernel p A k ρ hρ n hn Y hNY P Q hIP D F hact hD hproj);
  let E1 : GX → GXF := (wittCharPUnitizationFullChosenCokernelEquiv p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj);
  let E2 : GY → GYF := (wittCharPUnitizationFullChosenCokernelEquiv p A k ρ hρ n hn Y hNY P Q hIP D F hact hD hproj);
  let map1 : GX → GY := (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ hproj);
  let map2 : GXF → GYF := (wittCharPUnitizationFullChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ hproj);
  ∀ z : GX, E2 (map1 z) = map2 (E1 z) := by
  exact VasiuICM.wittCharPUnitizationFullChosenCokernelEquiv_natural p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ
end WittCharPUnitizationFullChosenCokernelOriginalConsumer
end VasiuICM
