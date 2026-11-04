import RequestProject.Reuse.IdealNormalFeedbackValue
import RequestProject.Reuse.WittFiniteTargetKernelScalarReadback
import RequestProject.Reuse.WittFiniteTargetRelativeRelation

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "B" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "σ" => wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
variable (l t l' t' : Type*) [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
local notation "P" => ((l → B) × (t → B))
local notation "P'" => ((l' → B) × (t' → B))
local notation "b" => Module.Basis.prod (Pi.basisFun B l) (Pi.basisFun B t)
local notation "b'" => Module.Basis.prod (Pi.basisFun B l') (Pi.basisFun B t')

/-- Actual scalar compatibility discharges the generic coefficient identification premises.
Type-level lets share only existing ideals and operators. -/
theorem wittFiniteTargetFeedback_identification :
    let H : Ideal B := I ⊔ K
    let hKI : K ≤ H := le_sup_right
    let D0 : H →ₛₗ[σ] B := wittFiniteTargetEnlargedDivided p k n hn hp
    let T0 : K →ₛₗ[σ] K := wittFiniteTargetRelativeDivided p k n hn
    ∀ (U : P ≃ₗ[B] P) (U' : P' ≃ₗ[B] P')
      (x : (l ⊕ t) × (l' ⊕ t') → K) (j : l ⊕ t) (i : l' ⊕ t'),
      (idealNormalFeedbackValue B p K σ T0 l t l' t' U U' x (j,i) : B) =
        (b').repr (idealNormalFeedbackLinearMap B p H K hKI σ D0 l t l' t' U U' x (b j)) i := by
  dsimp only
  intro U U' x j i
  exact idealNormalFeedbackValue_coe B p (I ⊔ K) K le_sup_right σ
    (wittFiniteTargetEnlargedDivided p k n hn hp) (wittFiniteTargetRelativeDivided p k n hn)
    l t l' t'
    (wittFiniteTargetRelativeDivided_frobenius_relation p k n hn)
    (wittFiniteTargetEnlargedDivided_kernel_inclusion p k n hn hp) U U' x j i

end VasiuICM
