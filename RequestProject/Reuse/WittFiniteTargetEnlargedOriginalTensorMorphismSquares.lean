import RequestProject.Reuse.WittFiniteTargetEnlargedOriginalNormalOperators
import RequestProject.Reuse.NormalOriginalSourceTensorMorphismSquares
import RequestProject.Reuse.WittFiniteTargetEnlargedStepDivided
import RequestProject.Reuse.WittFiniteTargetEnlargedKernel
import RequestProject.Reuse.WittFiniteTargetStepReadbacks

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetEnlargedOriginal_exists_tensorMorphismSquares"

noncomputable section
namespace VasiuICM
universe uK uP uP2

theorem wittFiniteTargetEnlargedOriginal_exists_tensorMorphismSquares :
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
    Module.Projective (A ⧸ I) (P ⧸ Q) →
    ∀ (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
    (∀ (a : I) (v : P) (q : Q), (q : P) = (a : A) • v → D q = δ a • F v) →
    Submodule.span A (Set.range D) = ⊤ →
    ∀ (Q' : Submodule A P') (hIP' : I • (⊤ : Submodule A P') ≤ Q'),
    letI := originalSubmoduleQuotientModule A P' I Q' hIP'
    Module.Projective (A ⧸ I) (P' ⧸ Q') →
    ∀ (D' : Q' →ₛₗ[σ] P') (F' : P' →ₛₗ[σ] P'),
    (∀ (a : I) (v : P') (q : Q'), (q : P') = (a : A) • v → D' q = δ a • F' v) →
    Submodule.span A (Set.range D') = ⊤ →
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
    ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
    ∃ U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)),
    ∃ r' s' : ℕ, ∃ e' : ((Fin r' → A) × (Fin s' → A)) ≃ₗ[A] P',
    ∃ hc' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r') (Fin s')),
    ∃ U' : ((Fin r' → A) × (Fin s' → A)) ≃ₗ[A] ((Fin r' → A) × (Fin s' → A)),
    (∀ q : LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
      e (idealNormalSubmoduleDivided A I σ δ (Fin r) (Fin s) U q) =
        D (normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc q)) ∧
    (∀ v : ((Fin r → A) × (Fin s → A)), e (idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U v) = F (e v)) ∧
    (∀ q : LinearMap.range (idealNormalInclusion A I (Fin r') (Fin s')),
      e' (idealNormalSubmoduleDivided A I σ δ (Fin r') (Fin s') U' q) =
        D' (normalCoordinateSubmoduleEquiv A P' I (Fin r') (Fin s') Q' e' hc' q)) ∧
    (∀ v : ((Fin r' → A) × (Fin s' → A)), e' (idealNormalFrobenius A σ (p:A) (Fin r') (Fin s') U' v) = F' (e' v)) ∧
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let f := wittFiniteTargetStepMap p k n hn
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let τ := wittFiniteTargetFrobenius p k n hn
    let δB := wittFiniteTargetDividedFrobenius p k n hn hp
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let hf : Function.Surjective f := wittFiniteTargetStepMap_surjective p k n hn
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    ∀ (g : P →ₗ[A] P') (hg : ∀ q : Q, g (q : P) ∈ Q')
      (gq : Q →ₗ[A] Q') (hcoe : ∀ q : Q, (gq q : P') = g (q : P)),
      (∀ q, g (D q) = D' (gq q)) → (∀ v, g (F v) = F' (g v)) →
      (∀ q : LinearMap.range (ringHomTensorMap A B f Q P Q.subtype),
        ringHomTensorMap A B f P P' g (normalOriginalSourceTensorDivided A B f I J (Fin r) (Fin s) P Q e hc hIJ hf τ δB U q) = normalOriginalSourceTensorDivided A B f I J (Fin r') (Fin s') P' Q' e' hc' hIJ hf τ δB U' (normalOriginalSourceTensorHodgeMorphism A B f P P' Q Q' g hg q)) ∧
      (∀ v : ringHomTensorCarrier A B f P,
        ringHomTensorMap A B f P P' g (normalOriginalSourceTensorFrobenius A B f (Fin r) (Fin s) P e τ (p:B) U v) = normalOriginalSourceTensorFrobenius A B f (Fin r') (Fin s') P' e' τ (p:B) U' (ringHomTensorMap A B f P P' g v)) :=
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
    have hnormal := wittFiniteTargetEnlargedOriginal_exists_normalOperators p k n hn hp P Q hIP hproj D F hact hD
    obtain ⟨r,s,e,hc,U,heD,heF⟩ := hnormal
    have hnormal' := wittFiniteTargetEnlargedOriginal_exists_normalOperators p k n hn hp P' Q' hIP' hproj' D' F' hact' hD'
    obtain ⟨r',s',e',hc',U',heD',heF'⟩ := hnormal'
    refine ⟨r,s,e,hc,U,r',s',e',hc',U',heD,heF,heD',heF',?_⟩
    intro B f J τ δB hIJ hf
    letI := ringHomTensorAddCommGroup A B f Q
    letI := ringHomTensorAddCommGroup A B f P
    letI := ringHomTensorAddCommGroup A B f Q'
    letI := ringHomTensorAddCommGroup A B f P'
    letI := ringHomTensorTargetModule A B f Q
    letI := ringHomTensorTargetModule A B f P
    letI := ringHomTensorTargetModule A B f Q'
    letI := ringHomTensorTargetModule A B f P'
    intro g hg gq hcoe hgD hgF
    have hDred := normalOriginalSource_divided_square A B f I J (Fin r) (Fin s) P Q e hc hIJ σ τ
      (idealNormalSubmoduleDivided A I σ δ (Fin r) (Fin s) U) (idealNormalSubmoduleDivided B J τ δB (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction A B f (Fin r) (Fin s) U)) D heD
      (idealNormalCanonicalReduction_divided A B f I J σ τ δ δB (Fin r) (Fin s) hIJ
        (wittFiniteTargetEnlargedStepMap p k n hn hp)
        (wittFiniteTargetEnlargedStepMap_coe p k n hn hp)
        (wittFiniteTargetStepMap_frobenius p k n hn)
        (wittFiniteTargetEnlargedStepMap_divided p k n hn hp) U)
    have hFred := normalOriginalSource_frobenius_square A B f (Fin r) (Fin s) P e σ τ
      (idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U) (idealNormalFrobenius B τ (p:B) (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction A B f (Fin r) (Fin s) U)) F heF
      (idealNormalCanonicalReduction_frobenius A B f σ τ (Fin r) (Fin s) (p:A) (p:B)
        (wittFiniteTargetStepMap_frobenius p k n hn) (map_natCast f p) U)
    have hDred' := normalOriginalSource_divided_square A B f I J (Fin r') (Fin s') P' Q' e' hc' hIJ σ τ
      (idealNormalSubmoduleDivided A I σ δ (Fin r') (Fin s') U') (idealNormalSubmoduleDivided B J τ δB (Fin r') (Fin s') (finiteCoordinateAutomorphismReduction A B f (Fin r') (Fin s') U')) D' heD'
      (idealNormalCanonicalReduction_divided A B f I J σ τ δ δB (Fin r') (Fin s') hIJ
        (wittFiniteTargetEnlargedStepMap p k n hn hp)
        (wittFiniteTargetEnlargedStepMap_coe p k n hn hp)
        (wittFiniteTargetStepMap_frobenius p k n hn)
        (wittFiniteTargetEnlargedStepMap_divided p k n hn hp) U')
    have hFred' := normalOriginalSource_frobenius_square A B f (Fin r') (Fin s') P' e' σ τ
      (idealNormalFrobenius A σ (p:A) (Fin r') (Fin s') U') (idealNormalFrobenius B τ (p:B) (Fin r') (Fin s') (finiteCoordinateAutomorphismReduction A B f (Fin r') (Fin s') U')) F' heF'
      (idealNormalCanonicalReduction_frobenius A B f σ τ (Fin r') (Fin s') (p:A) (p:B)
        (wittFiniteTargetStepMap_frobenius p k n hn) (map_natCast f p) U')
    constructor
    · intro q
      exact normalOriginalSourceTensorMorphism_divided_square A B f I J hf hIJ (Fin r) (Fin s) (Fin r') (Fin s') P P' Q Q' e e' hc hc' g hg
        τ δB U U' σ D D' hDred hDred' gq hcoe hgD q
    · intro v
      exact normalOriginalSourceTensorMorphism_frobenius_square A B f I J hf hIJ (Fin r) (Fin s) (Fin r') (Fin s') P P' Q Q' e e' hc hc' g hg
        τ (p:B) U U' σ F F' hFred hFred' hgF v

end VasiuICM
