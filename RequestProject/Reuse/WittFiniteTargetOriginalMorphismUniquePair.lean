import RequestProject.Reuse.WittFiniteTargetOriginalOperatorReadbacks
import RequestProject.Reuse.WittFiniteTargetNormalMorphismUniquePair
import RequestProject.Reuse.NormalCoordinateMorphismSquares
import RequestProject.Reuse.NormalOriginalMorphismReduction

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetOriginal_morphism_existsUnique_pair"

universe uK uL uT uL2 uT2 uM uN
noncomputable section
namespace VasiuICM

/-- Witness-level unique pair over original downstairs objects. Canonical normal morphism
laws are derived from the original laws and original operator reduction squares.
The full binders use seven independent universes, preserving the original Type* scope.
The unchanged original-type consumer is required to verify this declaration-boundary rewrite. -/
theorem wittFiniteTargetOriginal_morphism_existsUnique_pair :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l : Type uL) (t : Type uT) (l2 : Type uL2) (t2 : Type uT2) [Fintype l] [Fintype t] [Fintype l2] [Fintype t2]
  (M : Type uM) (N : Type uN) [AddCommGroup M] [Module (wittFiniteTargetRestrictedSubring p k n hn) M]
  [AddCommGroup N] [Module (wittFiniteTargetRestrictedSubring p k n hn) N],
    let r := wittFiniteTargetStepMap p k n hn
        let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
          (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker r
        let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
        let hIJ : Ideal.comap r J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
        let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
        let τ := wittFiniteTargetFrobenius p k n hn
        let DA := wittFiniteTargetEnlargedDivided p k n hn hp
        let DB := wittFiniteTargetDividedFrobenius p k n hn hp
        let Q := LinearMap.range (idealNormalInclusion (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I l t)
        let Q2 := LinearMap.range (idealNormalInclusion (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I l2 t2)
        ∀ (QM : Submodule (wittFiniteTargetRestrictedSubring p k n hn) M) (QN : Submodule (wittFiniteTargetRestrictedSubring p k n hn) N)
          (e : (((l → (wittFiniteTargetRestrictedSubring p k n hn)) × (t → (wittFiniteTargetRestrictedSubring p k n hn)))) ≃ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] M) (e2 : (((l2 → (wittFiniteTargetRestrictedSubring p k n hn)) × (t2 → (wittFiniteTargetRestrictedSubring p k n hn)))) ≃ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] N)
          (hc : QM.comap e.toLinearMap = LinearMap.range (idealNormalInclusion (wittFiniteTargetRestrictedSubring p k n hn) J l t))
          (hc2 : QN.comap e2.toLinearMap = LinearMap.range (idealNormalInclusion (wittFiniteTargetRestrictedSubring p k n hn) J l2 t2))
          (U : (((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))) ≃ₗ[(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))] (((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))))))) (U2 : (((l2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))) ≃ₗ[(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))] (((l2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))))
          (D : QM →ₛₗ[τ] M) (D2 : QN →ₛₗ[τ] N)
          (F : M →ₛₗ[τ] M) (F2 : N →ₛₗ[τ] N),
        let R := normalCoordinateOriginalReduction (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) r l t M e
        let R2 := normalCoordinateOriginalReduction (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) r l2 t2 N e2
        let RQ := normalCoordinateOriginalQReduction (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) r I J l t M QM e hc hIJ
        let RQ2 := normalCoordinateOriginalQReduction (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) r I J l2 t2 N QN e2 hc2 hIJ
        (∀ q : Q, R (idealNormalSubmoduleDivided (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I σ DA l t U q) = D (RQ q)) →
        (∀ v : (((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))), R (idealNormalFrobenius (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) σ (p:(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) l t U v) = F (R v)) →
        (∀ q : Q2, R2 (idealNormalSubmoduleDivided (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I σ DA l2 t2 U2 q) = D2 (RQ2 q)) →
        (∀ v : (((l2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))), R2 (idealNormalFrobenius (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) σ (p:(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) l2 t2 U2 v) = F2 (R2 v)) →
        ∀ (g : M →ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] N) (gq : QM →ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] QN),
          (∀ q : QM, (gq q : N) = g (q:M)) →
          (∀ q : QM, g (D q) = D2 (gq q)) →
          (∀ v : M, g (F v) = F2 (g v)) →
          ∃! fg : ((((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))) →ₗ[(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))] (((l2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))))))) × (Q →ₗ[(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))] Q2),
            (∀ q : Q, (fg.2 q : (((l2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))))))) = fg.1 (q:(((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))))) ∧
            fg.1.comp (idealNormalSubmoduleDivided (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I σ DA l t U) =
              (idealNormalSubmoduleDivided (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I σ DA l2 t2 U2).comp fg.2 ∧
            fg.1.comp (idealNormalFrobenius (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) σ (p:(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) l t U) =
              (idealNormalFrobenius (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) σ (p:(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) l2 t2 U2).comp fg.1 ∧
            (∀ v : (((l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))), R2 (fg.1 v) = g (R v)) ∧
            (∀ q : Q, RQ2 (fg.2 q) = gq (RQ q)) :=
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l : Type uL) (t : Type uT) (l2 : Type uL2) (t2 : Type uT2) [Fintype l] [Fintype t] [Fintype l2] [Fintype t2]
  (M : Type uM) (N : Type uN) [AddCommGroup M] [Module (wittFiniteTargetRestrictedSubring p k n hn) M]
  [AddCommGroup N] [Module (wittFiniteTargetRestrictedSubring p k n hn) N] => by
    intro r I J hIJ σ τ DA DB Q Q2 QM QN e e2 hc hc2 U U2 D D2 F F2 R R2 RQ RQ2 hoD hoF hoD2 hoF2 g gq hg hgD hgF
    have he := wittFiniteTargetOriginal_operator_readbacks p k n hn hp l t M
      QM e hc U D F hoD hoF
    have he2 := wittFiniteTargetOriginal_operator_readbacks p k n hn hp l2 t2 N
      QN e2 hc2 U2 D2 F2 hoD2 hoF2
    let V := finiteCoordinateAutomorphismReduction (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) r l t U
    let V2 := finiteCoordinateAutomorphismReduction (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) r l2 t2 U2
    let g0 := normalCoordinateMorphism (wittFiniteTargetRestrictedSubring p k n hn) M N l t l2 t2 e e2 g
    let gq0 := normalCoordinateQMorphism (wittFiniteTargetRestrictedSubring p k n hn) M N J l t l2 t2 QM QN e e2 hc hc2 gq
    have hg0 := normalCoordinateQMorphism_coe (wittFiniteTargetRestrictedSubring p k n hn) M N J l t l2 t2 QM QN e e2 hc hc2 g gq hg
    have hd0 := normalCoordinateMorphism_divided_square (wittFiniteTargetRestrictedSubring p k n hn) M N J l t l2 t2 QM QN e e2 hc hc2 τ
      (idealNormalSubmoduleDivided (wittFiniteTargetRestrictedSubring p k n hn) J τ DB l t V)
      (idealNormalSubmoduleDivided (wittFiniteTargetRestrictedSubring p k n hn) J τ DB l2 t2 V2) D D2 he.1 he2.1 g gq hgD
    have hf0 := normalCoordinateMorphism_frobenius_square (wittFiniteTargetRestrictedSubring p k n hn) M N l t l2 t2 e e2 τ
      (idealNormalFrobenius (wittFiniteTargetRestrictedSubring p k n hn) τ (p:(wittFiniteTargetRestrictedSubring p k n hn)) l t V)
      (idealNormalFrobenius (wittFiniteTargetRestrictedSubring p k n hn) τ (p:(wittFiniteTargetRestrictedSubring p k n hn)) l2 t2 V2) F F2 he.2 he2.2 g hgF
    have hx := wittFiniteTargetNormal_existsUnique_morphism_pair p k n hn hp l t l2 t2
      U U2 g0 gq0 hg0 hd0 hf0
    obtain ⟨fg,⟨hcoe,hD,hF,hr,hqr⟩,hu⟩ := hx
    have hro := (normalOriginalMorphismReduction_iff (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) r l t l2 t2 M N e e2 fg.1 g).mp hr
    have hqo : ∀ q : Q, RQ2 (fg.2 q) = gq (RQ q) := by
      intro q
      have h1 := congrArg (normalCoordinateSubmoduleEquiv (wittFiniteTargetRestrictedSubring p k n hn) N J l2 t2 QN e2 hc2) (hqr q)
      have h2 := normalCoordinateQMorphism_readback (wittFiniteTargetRestrictedSubring p k n hn) M N J l t l2 t2 QM QN e e2 hc hc2 gq
        (idealNormalSubmoduleReduction (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) r I J l t hIJ q)
      exact h1.trans h2
    refine ⟨fg,⟨hcoe,hD,hF,hro,hqo⟩,?_⟩
    intro fg' hh
    rcases hh with ⟨hc',hd',hf',hr',hq'⟩
    have hrc := (normalOriginalMorphismReduction_iff (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) r l t l2 t2 M N e e2 fg'.1 g).mpr hr'
    have heq := wittFiniteTargetNormal_morphism_unique p k n hn hp l t l2 t2
      U U2 fg'.1 fg.1 fg'.2 fg.2 hc' hcoe hd' hD hf' hF
      (fun v => (hrc v).trans (hr v).symm)
    exact Prod.ext heq.1 heq.2
end VasiuICM
