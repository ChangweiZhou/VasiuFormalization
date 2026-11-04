import RequestProject.Reuse.WittFiniteTargetOriginalMorphismUniquePair
import RequestProject.Reuse.NormalOriginalMorphismPairFunctorial

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetOriginal_morphism_pair_identity"

noncomputable section
namespace VasiuICM
universe uK uL uT uM
/-- Any lift of the original identity on the same fixed object lift is literally the
identity pair. The required unique pair is produced by the actual original-morphism theorem. -/
theorem wittFiniteTargetOriginal_morphism_pair_identity :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (M : Type uM) [AddCommGroup M] [Module (wittFiniteTargetRestrictedSubring p k n hn) M],
    let r := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker r
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let hIJ : Ideal.comap r J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let τ := wittFiniteTargetFrobenius p k n hn
    let DA := wittFiniteTargetEnlargedDivided p k n hn hp
    let Q := LinearMap.range (idealNormalInclusion (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I l t)
    ∀ (QM : Submodule (wittFiniteTargetRestrictedSubring p k n hn) M) (e : (((l → (wittFiniteTargetRestrictedSubring p k n hn)) × (t → (wittFiniteTargetRestrictedSubring p k n hn)))) ≃ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] M)
      (hc : QM.comap e.toLinearMap = LinearMap.range (idealNormalInclusion (wittFiniteTargetRestrictedSubring p k n hn) J l t))
      (U : (((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))) ≃ₗ[(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))] (((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))))))) (D : QM →ₛₗ[τ] M) (F : M →ₛₗ[τ] M),
    let R := normalCoordinateOriginalReduction (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) r l t M e
    let RQ := normalCoordinateOriginalQReduction (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) r I J l t M QM e hc hIJ
    (∀ q : Q, R (idealNormalSubmoduleDivided (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I σ DA l t U q) = D (RQ q)) →
    (∀ v : (((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))), R (idealNormalFrobenius (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) σ (p:(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) l t U v) = F (R v)) →
    ∀ fg : ((((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))) →ₗ[(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))] (((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))))))) × (Q →ₗ[(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))] Q),
      ((∀ q : Q, (fg.2 q : (((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))))))) = fg.1 (q:(((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))))) ∧
        fg.1.comp (idealNormalSubmoduleDivided (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I σ DA l t U) =
          (idealNormalSubmoduleDivided (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I σ DA l t U).comp fg.2 ∧
        fg.1.comp (idealNormalFrobenius (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) σ (p:(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) l t U) =
          (idealNormalFrobenius (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) σ (p:(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) l t U).comp fg.1 ∧
        (∀ v : (((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))), R (fg.1 v) = R v) ∧
        (∀ q : Q, RQ (fg.2 q) = RQ q)) →
      fg = (LinearMap.id, LinearMap.id) :=
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l : Type uL) (t : Type uT) [Fintype l] [Fintype t]
  (M : Type uM) [AddCommGroup M] [Module (wittFiniteTargetRestrictedSubring p k n hn) M] => by
  intro r I J hIJ σ τ DA Q QM e hc U D F R RQ hoD hoF fg hfg
  have hu := wittFiniteTargetOriginal_morphism_existsUnique_pair p k n hn hp
    l t l t M M QM QM e e hc hc U U D D F F hoD hoF hoD hoF
    (LinearMap.id : M →ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] M) (LinearMap.id : QM →ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] QM)
    (fun q => rfl) (fun q => rfl) (fun v => rfl)
  exact normalOriginalMorphismPair_identity (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) σ (((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))) M Q QM
    (idealNormalSubmoduleDivided (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I σ DA l t U)
    (idealNormalFrobenius (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) σ (p:(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) l t U) R RQ fg hfg hu

end VasiuICM
