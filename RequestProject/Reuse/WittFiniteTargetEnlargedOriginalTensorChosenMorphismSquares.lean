import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalTensorChosenPair
import RequestProject.Reuse.NativeTensorOperatorPairMorphismSquares

noncomputable section
namespace VasiuICM
universe uK uP uP2

theorem wittFiniteTargetEnlargedOriginal_tensorOperatorPair_morphism_squares :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  (P' : Type uP2) [AddCommGroup P']
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P']
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P']
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P'],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker (wittFiniteTargetStepMap p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let δ := wittFiniteTargetEnlargedDivided p k n hn hp
    ∀ (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q),
    letI := originalSubmoduleQuotientModule A P I Q hIP
    ∀ (hproj : Module.Projective (A ⧸ I) (P ⧸ Q)),
    ∀ (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
    ∀ (hact : ∀ (a : I) (v : P) (q : Q), (q : P) = (a : A) • v → D q = δ a • F v),
    ∀ (hD : Submodule.span A (Set.range D) = ⊤),
    ∀ (Q' : Submodule A P') (hIP' : I • (⊤ : Submodule A P') ≤ Q'),
    letI := originalSubmoduleQuotientModule A P' I Q' hIP'
    ∀ (hproj' : Module.Projective (A ⧸ I) (P' ⧸ Q')),
    ∀ (D' : Q' →ₛₗ[σ] P') (F' : P' →ₛₗ[σ] P'),
    ∀ (hact' : ∀ (a : I) (v : P') (q : Q'), (q : P') = (a : A) • v → D' q = δ a • F' v),
    ∀ (hD' : Submodule.span A (Set.range D') = ⊤),
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let f := wittFiniteTargetStepMap p k n hn
    let τ := wittFiniteTargetFrobenius p k n hn
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    let ops := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P Q hIP hproj D F hact hD;
    let ops' := wittFiniteTargetEnlargedOriginal_tensorOperatorPair p k n hn hp P' Q' hIP' hproj' D' F' hact' hD';
    ∀ (g : P →ₗ[A] P') (hg : ∀ q : Q, g (q : P) ∈ Q')
      (gq : Q →ₗ[A] Q') (hcoe : ∀ q : Q, (gq q : P') = g (q : P)),
      (∀ q, g (D q) = D' (gq q)) → (∀ v, g (F v) = F' (g v)) →
      (ringHomTensorMap A B f P P' g).comp ops.1 =
        ops'.1.comp (ringHomTensorMap A B f P P' g) ∧
      (ringHomTensorMap A B f P P' g).comp ops.2 =
        ops'.2.comp (normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' g hg)
 :=
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  (P' : Type uP2) [AddCommGroup P']
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P']
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P']
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P'] => by
    intro A I σ δ Q hIP
    letI := originalSubmoduleQuotientModule A P I Q hIP
    intro hproj D F hact hD Q' hIP'
    letI := originalSubmoduleQuotientModule A P' I Q' hIP'
    intro hproj' D' F' hact' hD'
    intro B f τ
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    intro ops ops' g hg gq hcoe hgD hgF
    apply nativeTensorOperatorPair_morphism_squares
      A B f P P' Q Q' σ τ F D F' D' g hg gq hcoe hgF hgD ops ops'
    · exact wittFiniteTargetEnlargedOriginal_tensorOperatorPair_spec p k n hn hp P Q hIP hproj D F hact hD
    · exact wittFiniteTargetEnlargedOriginal_tensorOperatorPair_spec p k n hn hp P' Q' hIP' hproj' D' F' hact' hD'

end VasiuICM
