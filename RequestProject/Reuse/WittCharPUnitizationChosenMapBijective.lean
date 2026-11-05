import RequestProject.Reuse.WittCharPUnitizationChosenCokernel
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
local instance charXChosenBijective : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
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
local instance charYChosenBijective : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
include hact hD in
theorem wittCharPUnitizationChosenCokernelMap_bijective (hφ : Function.Bijective φ) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  Function.Bijective (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  let e := Equiv.ofBijective φ hφ
  let ψ : Y →ₙₐ[A] X := NonUnitalAlgHom.inverse φ e.symm e.left_inv e.right_inv
  have hl : ψ.comp φ = NonUnitalAlgHom.id A X := by
    ext x
    exact e.left_inv x
  have hr : φ.comp ψ = NonUnitalAlgHom.id A Y := by
    ext y
    exact e.right_inv y
  let forward := (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ hproj)
  let backward := (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn Y hNY P Q hIP D F hact hD X hNX ψ hproj)
  have left : Function.LeftInverse backward forward := by
    intro z
    have hc := wittCharPUnitizationChosenCokernelMap_comp p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ X hNX ψ hproj z
    exact hc.trans ((congrArg (fun t : X →ₙₐ[A] X =>
      (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD X hNX t hproj) z) hl).trans
      (wittCharPUnitizationChosenCokernelMap_id p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj z))
  have right : Function.RightInverse backward forward := by
    intro z
    have hc := wittCharPUnitizationChosenCokernelMap_comp p A k ρ hρ n hn Y hNY P Q hIP D F hact hD X hNX ψ Y hNY φ hproj z
    exact hc.trans ((congrArg (fun t : Y →ₙₐ[A] Y =>
      (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn Y hNY P Q hIP D F hact hD Y hNY t hproj) z) hr).trans
      (wittCharPUnitizationChosenCokernelMap_id p A k ρ hρ n hn Y hNY P Q hIP D F hact hD hproj z))
  exact ⟨left.injective, right.surjective⟩

end VasiuICM
