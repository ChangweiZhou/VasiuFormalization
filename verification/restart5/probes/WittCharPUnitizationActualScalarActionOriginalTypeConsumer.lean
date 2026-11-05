import RequestProject.Reuse.WittCharPUnitizationActualScalarAction
noncomputable section
open TensorProduct
open VasiuICM
namespace WittCharPUnitizationActualScalarActionOriginalConsumer
universe uA uk uX uY uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance charXActualScalarAction : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (h2 : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^2 = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)


include hact hD in
theorem wittCharPUnitizationSquareZeroATangentEquiv_scalarMap_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  let G := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj);
  let V := (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q));
  let tangent : G → X ⊗[A] V := (wittCharPUnitizationSquareZeroATangentEquiv p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj);
  let actual : A → G → G := fun a => (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD X d hd (VasiuNilpotentSplitTest.squareZeroScalarMap A X h2 a) hproj);
  ∀ a z, tangent (actual a z) = a • tangent z := by
  exact VasiuICM.wittCharPUnitizationSquareZeroATangentEquiv_scalarMap p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD

include hact hD in
def wittCharPUnitizationSquareZeroCokernelModule_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  Module A (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) := by
  exact VasiuICM.wittCharPUnitizationSquareZeroCokernelModule p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD

include hact hD in
theorem wittCharPUnitizationSquareZeroCokernelModule_smul_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  let G := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj);
  letI := (wittCharPUnitizationSquareZeroCokernelModule p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj);
  let actual : A → G → G := fun a => (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD X d hd (VasiuNilpotentSplitTest.squareZeroScalarMap A X h2 a) hproj);
  ∀ (a : A) (z : G), a • z = actual a z := by
  exact VasiuICM.wittCharPUnitizationSquareZeroCokernelModule_smul p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD

end WittCharPUnitizationActualScalarActionOriginalConsumer
