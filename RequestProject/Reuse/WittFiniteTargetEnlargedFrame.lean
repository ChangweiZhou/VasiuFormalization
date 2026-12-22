import RequestProject.Reuse.WittFiniteTargetEnlargedDividedReadbacks
import RequestProject.Reuse.WittFiniteTargetStepKernelJacobson

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (n : ℕ) (hn : 1≤n) (hp : 3≤p)
local notation "B" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))
local notation "K" => RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "σ" => wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))

theorem wittFiniteTargetEnlarged_jacobson :
    (I ⊔ K) ⊔ Ideal.span {(p:B)} ≤ Ring.jacobson B := by
  have h := wittFiniteTarget_kernel_prime_le_jacobson p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
  apply sup_le
  · apply sup_le
    · exact le_trans le_sup_left h
    · exact wittFiniteTargetStepKernel_le_jacobson p k n hn
  · exact le_trans le_sup_right h

theorem wittFiniteTargetEnlargedDivided_span_range :
    Submodule.span B (Set.range (wittFiniteTargetEnlargedDivided p k n hn hp)) = ⊤ := by
  let e := wittFiniteTargetVOne p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp
  have he := wittFiniteTargetEnlargedDivided_left p k n hn hp e
  have he1 := wittFiniteTargetDividedFrobenius_VOne p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp
  have h1 : (1:B) ∈ Submodule.span B (Set.range (wittFiniteTargetEnlargedDivided p k n hn hp)) :=
    Submodule.subset_span ⟨submoduleSupAddition B B I K (e,0),he.trans he1⟩
  apply top_unique
  intro a ha
  simpa only [smul_eq_mul,mul_one] using!
    (Submodule.span B (Set.range (wittFiniteTargetEnlargedDivided p k n hn hp))).smul_mem a h1

def wittFiniteTargetEnlargedFrameData : FrobeniusFrameData p B (I ⊔ K) σ where
  divided := wittFiniteTargetEnlargedDivided p k n hn hp
  image_span := wittFiniteTargetEnlargedDivided_span_range p k n hn hp
  frobenius_mod := wittFiniteTarget_frobenius_mod_p p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)) hp
  jacobson := wittFiniteTargetEnlarged_jacobson p k n hn
end VasiuICM
