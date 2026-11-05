import RequestProject.Reuse.WittCharPUnitizationFullRelativeCokernelNaturality
noncomputable section
namespace VasiuICM
namespace WittCharPUnitizationFullRelativeCokernelNaturalityOriginalConsumer
open TensorProduct
universe uA uk uX uY uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance fullUnitizationNaturalityCharX : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)


variable (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (e : ℕ) (he : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^e = ⊥)
  (φ : X →ₙₐ[A] Y)
local instance fullUnitizationNaturalityCharY : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
include hact hD in
theorem wittCharPUnitizationFullRelativeCokernelEquiv_natural_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let GX := wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj;
  let GXF := wittCharPUnitizationFullRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj;
  let GY := wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn Y e he P Q hIP D F hact hD hproj;
  let GYF := wittCharPUnitizationFullRelativeCokernel p A k ρ hρ n hn Y e he P Q hIP D F hact hD hproj;
  let E1 : GX → GXF := (wittCharPUnitizationFullRelativeCokernelEquiv p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj);
  let E2 : GY → GYF := (wittCharPUnitizationFullRelativeCokernelEquiv p A k ρ hρ n hn Y e he P Q hIP D F hact hD hproj);
  let map1 : GX → GY := (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ hproj);
  let map2 : GXF → GYF := (wittCharPUnitizationFullRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ hproj);
  ∀ z : GX, E2 (map1 z) = map2 (E1 z) := by
  exact VasiuICM.wittCharPUnitizationFullRelativeCokernelEquiv_natural p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ
end WittCharPUnitizationFullRelativeCokernelNaturalityOriginalConsumer
end VasiuICM
