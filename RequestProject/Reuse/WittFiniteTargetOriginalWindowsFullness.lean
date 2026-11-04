import RequestProject.Reuse.WittFiniteTargetOriginalMorphismUniquePair

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetOriginalWindows_exists_lifts_and_unique_morphisms"

universe uK uM uL uT uN uL2 uT2
noncomputable section
namespace VasiuICM
/-- Choose both original-object normal lifts before quantifying over original morphisms.
Normal decompositions are legitimate explicit input; no weaker-axiom complement construction
or categorical/group classification is claimed. -/
theorem wittFiniteTargetOriginalWindows_exists_lifts_and_unique_morphisms :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (M : Type uM) (L : Type uL) (T : Type uT) (N : Type uN) (L2 : Type uL2) (T2 : Type uT2)
  [AddCommGroup M] [Module (wittFiniteTargetRestrictedSubring p k n hn) M]
  [AddCommGroup L] [Module (wittFiniteTargetRestrictedSubring p k n hn) L]
  [AddCommGroup T] [Module (wittFiniteTargetRestrictedSubring p k n hn) T]
  [AddCommGroup N] [Module (wittFiniteTargetRestrictedSubring p k n hn) N]
  [AddCommGroup L2] [Module (wittFiniteTargetRestrictedSubring p k n hn) L2]
  [AddCommGroup T2] [Module (wittFiniteTargetRestrictedSubring p k n hn) T2]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k n hn) M]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k n hn) M]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k n hn) N]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k n hn) N]
    (QM : Submodule (wittFiniteTargetRestrictedSubring p k n hn) M) (QN : Submodule (wittFiniteTargetRestrictedSubring p k n hn) N)
    (d : (L × T) ≃ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] M) (d2 : (L2 × T2) ≃ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] N)
    (hQ : QM = ((⊤ : Submodule (wittFiniteTargetRestrictedSubring p k n hn) L).prod ((RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)) • (⊤ : Submodule (wittFiniteTargetRestrictedSubring p k n hn) T))).map d.toLinearMap)
    (hQ2 : QN = ((⊤ : Submodule (wittFiniteTargetRestrictedSubring p k n hn) L2).prod ((RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)) • (⊤ : Submodule (wittFiniteTargetRestrictedSubring p k n hn) T2))).map d2.toLinearMap)
    (D : QM →ₛₗ[(wittFiniteTargetFrobenius p k n hn)] M) (D2 : QN →ₛₗ[(wittFiniteTargetFrobenius p k n hn)] N)
    (F : M →ₛₗ[(wittFiniteTargetFrobenius p k n hn)] M) (F2 : N →ₛₗ[(wittFiniteTargetFrobenius p k n hn)] N)
    (hact : ∀ (a : ↥(RingHom.ker (wittFiniteTargetConstantCoeff p k n hn))) (v : M) (q : QM), (q:M) = (a:(wittFiniteTargetRestrictedSubring p k n hn)) • v → D q = (wittFiniteTargetDividedFrobenius p k n hn hp) a • F v)
    (hact2 : ∀ (a : ↥(RingHom.ker (wittFiniteTargetConstantCoeff p k n hn))) (v : N) (q : QN), (q:N) = (a:(wittFiniteTargetRestrictedSubring p k n hn)) • v → D2 q = (wittFiniteTargetDividedFrobenius p k n hn hp) a • F2 v)
    (hD : Submodule.span (wittFiniteTargetRestrictedSubring p k n hn) (Set.range D) = ⊤)
    (hD2 : Submodule.span (wittFiniteTargetRestrictedSubring p k n hn) (Set.range D2) = ⊤),
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let hIJ : Ideal.comap f (RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)) = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let DA := wittFiniteTargetEnlargedDivided p k n hn hp
    ∃ l t l2 t2 : ℕ,
    ∃ e : ((Fin l → (wittFiniteTargetRestrictedSubring p k n hn)) × (Fin t → (wittFiniteTargetRestrictedSubring p k n hn))) ≃ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] M,
    ∃ e2 : ((Fin l2 → (wittFiniteTargetRestrictedSubring p k n hn)) × (Fin t2 → (wittFiniteTargetRestrictedSubring p k n hn))) ≃ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] N,
    ∃ hc : QM.comap e.toLinearMap = LinearMap.range (idealNormalInclusion (wittFiniteTargetRestrictedSubring p k n hn) (RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)) (Fin l) (Fin t)),
    ∃ hc2 : QN.comap e2.toLinearMap = LinearMap.range (idealNormalInclusion (wittFiniteTargetRestrictedSubring p k n hn) (RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)) (Fin l2) (Fin t2)),
    ∃ U : ((Fin l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (Fin t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))))) ≃ₗ[(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))] ((Fin l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (Fin t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))))),
    ∃ U2 : ((Fin l2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (Fin t2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))))) ≃ₗ[(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))] ((Fin l2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (Fin t2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))))),
    let P := ((Fin l → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (Fin t → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))
    let P2 := ((Fin l2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) × (Fin t2 → (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))))
    let Q := LinearMap.range (idealNormalInclusion (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I (Fin l) (Fin t))
    let Q2 := LinearMap.range (idealNormalInclusion (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I (Fin l2) (Fin t2))
    let R := normalCoordinateOriginalReduction (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) f (Fin l) (Fin t) M e
    let R2 := normalCoordinateOriginalReduction (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) f (Fin l2) (Fin t2) N e2
    let RQ := normalCoordinateOriginalQReduction (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) f I (RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)) (Fin l) (Fin t) M QM e hc hIJ
    let RQ2 := normalCoordinateOriginalQReduction (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) (wittFiniteTargetRestrictedSubring p k n hn) f I (RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)) (Fin l2) (Fin t2) N QN e2 hc2 hIJ
    (∀ q : Q, R (idealNormalSubmoduleDivided (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I σ DA (Fin l) (Fin t) U q) = D (RQ q)) ∧
    (∀ v : P, R (idealNormalFrobenius (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) σ (p:(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) (Fin l) (Fin t) U v) = F (R v)) ∧
    QM.comap R = Q ∧ Function.Surjective R ∧ Function.Surjective RQ ∧
    (∀ q : Q2, R2 (idealNormalSubmoduleDivided (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I σ DA (Fin l2) (Fin t2) U2 q) = D2 (RQ2 q)) ∧
    (∀ v : P2, R2 (idealNormalFrobenius (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) σ (p:(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) (Fin l2) (Fin t2) U2 v) = F2 (R2 v)) ∧
    QN.comap R2 = Q2 ∧ Function.Surjective R2 ∧ Function.Surjective RQ2 ∧
    ∀ (g : M →ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] N) (gq : QM →ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] QN),
      (∀ q : QM, (gq q : N) = g (q:M)) →
      (∀ q : QM, g (D q) = D2 (gq q)) →
      (∀ v : M, g (F v) = F2 (g v)) →
      ∃! fg : (P →ₗ[(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))] P2) × (Q →ₗ[(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))] Q2),
        (∀ q : Q, (fg.2 q : P2) = fg.1 (q:P)) ∧
        fg.1.comp (idealNormalSubmoduleDivided (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I σ DA (Fin l) (Fin t) U) =
          (idealNormalSubmoduleDivided (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) I σ DA (Fin l2) (Fin t2) U2).comp fg.2 ∧
        fg.1.comp (idealNormalFrobenius (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) σ (p:(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) (Fin l) (Fin t) U) =
          (idealNormalFrobenius (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) σ (p:(wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n)))) (Fin l2) (Fin t2) U2).comp fg.1 ∧
        (∀ v : P, R2 (fg.1 v) = g (R v)) ∧
        (∀ q : Q, RQ2 (fg.2 q) = gq (RQ q)) :=
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (M : Type uM) (L : Type uL) (T : Type uT) (N : Type uN) (L2 : Type uL2) (T2 : Type uT2)
  [AddCommGroup M] [Module (wittFiniteTargetRestrictedSubring p k n hn) M]
  [AddCommGroup L] [Module (wittFiniteTargetRestrictedSubring p k n hn) L]
  [AddCommGroup T] [Module (wittFiniteTargetRestrictedSubring p k n hn) T]
  [AddCommGroup N] [Module (wittFiniteTargetRestrictedSubring p k n hn) N]
  [AddCommGroup L2] [Module (wittFiniteTargetRestrictedSubring p k n hn) L2]
  [AddCommGroup T2] [Module (wittFiniteTargetRestrictedSubring p k n hn) T2]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k n hn) M]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k n hn) M]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k n hn) N]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k n hn) N]
    (QM : Submodule (wittFiniteTargetRestrictedSubring p k n hn) M) (QN : Submodule (wittFiniteTargetRestrictedSubring p k n hn) N)
    (d : (L × T) ≃ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] M) (d2 : (L2 × T2) ≃ₗ[(wittFiniteTargetRestrictedSubring p k n hn)] N)
    (hQ : QM = ((⊤ : Submodule (wittFiniteTargetRestrictedSubring p k n hn) L).prod ((RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)) • (⊤ : Submodule (wittFiniteTargetRestrictedSubring p k n hn) T))).map d.toLinearMap)
    (hQ2 : QN = ((⊤ : Submodule (wittFiniteTargetRestrictedSubring p k n hn) L2).prod ((RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)) • (⊤ : Submodule (wittFiniteTargetRestrictedSubring p k n hn) T2))).map d2.toLinearMap)
    (D : QM →ₛₗ[(wittFiniteTargetFrobenius p k n hn)] M) (D2 : QN →ₛₗ[(wittFiniteTargetFrobenius p k n hn)] N)
    (F : M →ₛₗ[(wittFiniteTargetFrobenius p k n hn)] M) (F2 : N →ₛₗ[(wittFiniteTargetFrobenius p k n hn)] N)
    (hact : ∀ (a : ↥(RingHom.ker (wittFiniteTargetConstantCoeff p k n hn))) (v : M) (q : QM), (q:M) = (a:(wittFiniteTargetRestrictedSubring p k n hn)) • v → D q = (wittFiniteTargetDividedFrobenius p k n hn hp) a • F v)
    (hact2 : ∀ (a : ↥(RingHom.ker (wittFiniteTargetConstantCoeff p k n hn))) (v : N) (q : QN), (q:N) = (a:(wittFiniteTargetRestrictedSubring p k n hn)) • v → D2 q = (wittFiniteTargetDividedFrobenius p k n hn hp) a • F2 v)
    (hD : Submodule.span (wittFiniteTargetRestrictedSubring p k n hn) (Set.range D) = ⊤)
    (hD2 : Submodule.span (wittFiniteTargetRestrictedSubring p k n hn) (Set.range D2) = ⊤) => by
  intro f I hIJ σ DA
  have hm := wittFiniteTargetOriginalWindow_exists_lift p k n hn hp M L T QM d hQ D F hact hD
  have hn0 := wittFiniteTargetOriginalWindow_exists_lift p k n hn hp N L2 T2 QN d2 hQ2 D2 F2 hact2 hD2
  obtain ⟨l,t,e,hc,U,hoD,hoF,hpre,hs,hqs⟩ := hm
  obtain ⟨l2,t2,e2,hc2,U2,hoD2,hoF2,hpre2,hs2,hqs2⟩ := hn0
  refine ⟨l,t,l2,t2,e,e2,hc,hc2,U,U2,hoD,hoF,hpre,hs,hqs,hoD2,hoF2,hpre2,hs2,hqs2,?_⟩
  intro g gq hg hgD hgF
  exact wittFiniteTargetOriginal_morphism_existsUnique_pair p k n hn hp
    (Fin l) (Fin t) (Fin l2) (Fin t2) M N QM QN e e2 hc hc2 U U2 D D2 F F2
    hoD hoF hoD2 hoF2 g gq hg hgD hgF
end VasiuICM
