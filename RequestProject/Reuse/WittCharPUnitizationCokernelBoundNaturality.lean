import RequestProject.Reuse.WittCharPUnitizationCokernelBoundEquiv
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
  (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance charXBoundNaturality : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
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
local instance charYBoundNaturality : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
variable (Z : Type uZ) [NonUnitalCommRing Z] [Module A Z]
  [IsScalarTower A Z Z] [SMulCommClass A Z Z]
  (j : ℕ) (hj : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Z))^j = ⊥)
  (ψ : Y →ₙₐ[A] Z)
local instance charZBoundNaturality : CharP (Unitization A Z) p := VasiuNilpotentSplitTest.characteristic A Z p

variable (d₂ : ℕ) (hd₂ : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d₂ = ⊥)
  (e₂ : ℕ) (he₂ : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^e₂ = ⊥)

include hact hD in
theorem wittCharPUnitizationCokernelBoundEquiv_natural :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let CD := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj);
  let CE := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn Y e he P Q hIP D F hact hD hproj);
  let CD₂ := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d₂ hd₂ P Q hIP D F hact hD hproj);
  let CE₂ := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn Y e₂ he₂ P Q hIP D F hact hD hproj);
  let first : CD → CE := (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ hproj);
  let targetChange : CE → CE₂ := (wittCharPUnitizationCokernelBoundEquiv p A k ρ hρ n hn Y e he P Q hIP D F hact hD e₂ he₂ hproj);
  let sourceChange : CD → CD₂ := (wittCharPUnitizationCokernelBoundEquiv p A k ρ hρ n hn X d hd P Q hIP D F hact hD d₂ hd₂ hproj);
  let second : CD₂ → CE₂ := (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d₂ hd₂ P Q hIP D F hact hD Y e₂ he₂ φ hproj);
  ∀ q, targetChange (first q) = second (sourceChange q) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj CD CE CD₂ CE₂ first targetChange sourceChange second q
  exact (wittCharPUnitizationRelativeCokernelMap_comp p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ Y e₂ he₂ (NonUnitalAlgHom.id A Y) hproj q).trans
    (wittCharPUnitizationRelativeCokernelMap_comp p A k ρ hρ n hn X d hd P Q hIP D F hact hD X d₂ hd₂ (NonUnitalAlgHom.id A X) Y e₂ he₂ φ hproj q).symm

end VasiuICM
