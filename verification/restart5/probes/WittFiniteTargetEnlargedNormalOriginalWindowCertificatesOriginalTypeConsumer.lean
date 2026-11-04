import RequestProject.Reuse.WittFiniteTargetEnlargedNormalOriginalWindowCertificates

noncomputable section
namespace VasiuICM

example :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l : Type*) (t : Type*) [Fintype l] [Fintype t],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker (wittFiniteTargetStepMap p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let δ := wittFiniteTargetEnlargedDivided p k n hn hp
    ∀ U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)),
      Module.Finite A ((l → A) × (t → A)) ∧ Module.Free A ((l → A) × (t → A)) ∧ Module.Projective A ((l → A) × (t → A)) ∧
      ∃ hIP : I • (⊤ : Submodule A ((l → A) × (t → A))) ≤ (LinearMap.range (idealNormalInclusion A I l t)),
      letI := originalSubmoduleQuotientModule A ((l → A) × (t → A)) I (LinearMap.range (idealNormalInclusion A I l t)) hIP
      Module.Finite (A ⧸ I) (((l → A) × (t → A)) ⧸ (LinearMap.range (idealNormalInclusion A I l t))) ∧
      Module.Free (A ⧸ I) (((l → A) × (t → A)) ⧸ (LinearMap.range (idealNormalInclusion A I l t))) ∧
      Module.Projective (A ⧸ I) (((l → A) × (t → A)) ⧸ (LinearMap.range (idealNormalInclusion A I l t))) ∧
      (∀ (a : I) (v : ((l → A) × (t → A))) (q : (LinearMap.range (idealNormalInclusion A I l t))), (q : ((l → A) × (t → A))) = (a : A) • v →
        idealNormalSubmoduleDivided A I σ δ l t U q =
          δ a • idealNormalFrobenius A σ (p:A) l t U v) ∧
      Submodule.span A (Set.range (idealNormalSubmoduleDivided A I σ δ l t U)) = ⊤ :=
  wittFiniteTargetEnlargedNormal_originalWindow_certificates

end VasiuICM
