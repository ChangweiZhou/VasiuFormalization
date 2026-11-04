import RequestProject.Reuse.WittFiniteTargetOriginalMorphismUniquePair
import RequestProject.Reuse.NormalOriginalMorphismPairFunctorial

universe uK uL1 uT1 uL2 uT2 uL3 uT3 uM1 uM2 uM3
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetOriginal_morphism_pair_composition"

noncomputable section
namespace VasiuICM

/-- Composition over three fixed original-object lifts. The middle lift is literally the
same on both arrows, and actual M1480 uniqueness is produced internally. -/
theorem wittFiniteTargetOriginal_morphism_pair_composition :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l1 : Type uL1) (t1 : Type uT1) (l2 : Type uL2) (t2 : Type uT2) (l3 : Type uL3) (t3 : Type uT3)
  [Fintype l1] [Fintype t1] [Fintype l2] [Fintype t2] [Fintype l3] [Fintype t3]
  (M1 : Type uM1) (M2 : Type uM2) (M3 : Type uM3)
  [AddCommGroup M1] [Module (wittFiniteTargetRestrictedSubring p k n hn) M1] [AddCommGroup M2] [Module (wittFiniteTargetRestrictedSubring p k n hn) M2] [AddCommGroup M3] [Module (wittFiniteTargetRestrictedSubring p k n hn) M3],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let r := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker r
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let hIJ : Ideal.comap r J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let τ := wittFiniteTargetFrobenius p k n hn
    let DA := wittFiniteTargetEnlargedDivided p k n hn hp
    let P1 := ((l1 → A) × (t1 → A))
    let Q1 := LinearMap.range (idealNormalInclusion A I l1 t1)
    let P2 := ((l2 → A) × (t2 → A))
    let Q2 := LinearMap.range (idealNormalInclusion A I l2 t2)
    let P3 := ((l3 → A) × (t3 → A))
    let Q3 := LinearMap.range (idealNormalInclusion A I l3 t3)
    ∀ (QM1 : Submodule B M1)
      (e1 : ((l1 → B) × (t1 → B)) ≃ₗ[B] M1)
      (hc1 : QM1.comap e1.toLinearMap = LinearMap.range (idealNormalInclusion B J l1 t1))
      (U1 : P1 ≃ₗ[A] P1) (D1 : QM1 →ₛₗ[τ] M1) (F1 : M1 →ₛₗ[τ] M1)
      (QM2 : Submodule B M2)
      (e2 : ((l2 → B) × (t2 → B)) ≃ₗ[B] M2)
      (hc2 : QM2.comap e2.toLinearMap = LinearMap.range (idealNormalInclusion B J l2 t2))
      (U2 : P2 ≃ₗ[A] P2) (D2 : QM2 →ₛₗ[τ] M2) (F2 : M2 →ₛₗ[τ] M2)
      (QM3 : Submodule B M3)
      (e3 : ((l3 → B) × (t3 → B)) ≃ₗ[B] M3)
      (hc3 : QM3.comap e3.toLinearMap = LinearMap.range (idealNormalInclusion B J l3 t3))
      (U3 : P3 ≃ₗ[A] P3) (D3 : QM3 →ₛₗ[τ] M3) (F3 : M3 →ₛₗ[τ] M3),
    let R1 := normalCoordinateOriginalReduction A B r l1 t1 M1 e1
    let RQ1 := normalCoordinateOriginalQReduction A B r I J l1 t1 M1 QM1 e1 hc1 hIJ
    let DU1 := idealNormalSubmoduleDivided A I σ DA l1 t1 U1
    let FU1 := idealNormalFrobenius A σ (p:A) l1 t1 U1
    let R2 := normalCoordinateOriginalReduction A B r l2 t2 M2 e2
    let RQ2 := normalCoordinateOriginalQReduction A B r I J l2 t2 M2 QM2 e2 hc2 hIJ
    let DU2 := idealNormalSubmoduleDivided A I σ DA l2 t2 U2
    let FU2 := idealNormalFrobenius A σ (p:A) l2 t2 U2
    let R3 := normalCoordinateOriginalReduction A B r l3 t3 M3 e3
    let RQ3 := normalCoordinateOriginalQReduction A B r I J l3 t3 M3 QM3 e3 hc3 hIJ
    let DU3 := idealNormalSubmoduleDivided A I σ DA l3 t3 U3
    let FU3 := idealNormalFrobenius A σ (p:A) l3 t3 U3
    (∀ q : Q1, R1 (DU1 q) = D1 (RQ1 q)) →
    (∀ v : P1, R1 (FU1 v) = F1 (R1 v)) →
    (∀ q : Q2, R2 (DU2 q) = D2 (RQ2 q)) →
    (∀ v : P2, R2 (FU2 v) = F2 (R2 v)) →
    (∀ q : Q3, R3 (DU3 q) = D3 (RQ3 q)) →
    (∀ v : P3, R3 (FU3 v) = F3 (R3 v)) →
    ∀ (g12 : M1 →ₗ[B] M2) (g23 : M2 →ₗ[B] M3)
      (gq12 : QM1 →ₗ[B] QM2) (gq23 : QM2 →ₗ[B] QM3),
    (∀ q : QM1, (gq12 q : M2) = g12 (q:M1)) →
    (∀ q : QM1, g12 (D1 q) = D2 (gq12 q)) →
    (∀ v : M1, g12 (F1 v) = F2 (g12 v)) →
    (∀ q : QM2, (gq23 q : M3) = g23 (q:M2)) →
    (∀ q : QM2, g23 (D2 q) = D3 (gq23 q)) →
    (∀ v : M2, g23 (F2 v) = F3 (g23 v)) →
    ∀ (fg12 : (P1 →ₗ[A] P2) × (Q1 →ₗ[A] Q2)) (fg23 : (P2 →ₗ[A] P3) × (Q2 →ₗ[A] Q3)) (fg13 : (P1 →ₗ[A] P3) × (Q1 →ₗ[A] Q3)),
    ((∀ q : Q1, (fg12.2 q : P2) = fg12.1 (q:P1)) ∧
      fg12.1.comp DU1 = DU2.comp fg12.2 ∧
      fg12.1.comp FU1 = FU2.comp fg12.1 ∧
      (∀ v : P1, R2 (fg12.1 v) = g12 (R1 v)) ∧
      (∀ q : Q1, RQ2 (fg12.2 q) = gq12 (RQ1 q))) →
    ((∀ q : Q2, (fg23.2 q : P3) = fg23.1 (q:P2)) ∧
      fg23.1.comp DU2 = DU3.comp fg23.2 ∧
      fg23.1.comp FU2 = FU3.comp fg23.1 ∧
      (∀ v : P2, R3 (fg23.1 v) = g23 (R2 v)) ∧
      (∀ q : Q2, RQ3 (fg23.2 q) = gq23 (RQ2 q))) →
    ((∀ q : Q1, (fg13.2 q : P3) = fg13.1 (q:P1)) ∧
      fg13.1.comp DU1 = DU3.comp fg13.2 ∧
      fg13.1.comp FU1 = FU3.comp fg13.1 ∧
      (∀ v : P1, R3 (fg13.1 v) = (g23.comp g12) (R1 v)) ∧
      (∀ q : Q1, RQ3 (fg13.2 q) = (gq23.comp gq12) (RQ1 q))) →
    fg13 = (fg23.1.comp fg12.1, fg23.2.comp fg12.2) :=
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l1 : Type uL1) (t1 : Type uT1) (l2 : Type uL2) (t2 : Type uT2) (l3 : Type uL3) (t3 : Type uT3)
  [Fintype l1] [Fintype t1] [Fintype l2] [Fintype t2] [Fintype l3] [Fintype t3]
  (M1 : Type uM1) (M2 : Type uM2) (M3 : Type uM3)
  [AddCommGroup M1] [Module (wittFiniteTargetRestrictedSubring p k n hn) M1] [AddCommGroup M2] [Module (wittFiniteTargetRestrictedSubring p k n hn) M2] [AddCommGroup M3] [Module (wittFiniteTargetRestrictedSubring p k n hn) M3] => by
    intro A B r I J hIJ σ τ DA P1 Q1 P2 Q2 P3 Q3
      QM1 e1 hc1 U1 D1 F1 QM2 e2 hc2 U2 D2 F2 QM3 e3 hc3 U3 D3 F3
      R1 RQ1 DU1 FU1 R2 RQ2 DU2 FU2 R3 RQ3 DU3 FU3
      hoD1 hoF1 hoD2 hoF2 hoD3 hoF3 g12 g23 gq12 gq23
      hg12 hgD12 hgF12 hg23 hgD23 hgF23 fg12 fg23 fg13 h12 h23 h13
    have hcoe : ∀ q : QM1, ((gq23.comp gq12) q : M3) = (g23.comp g12) (q:M1) := by
      intro q
      exact (hg23 (gq12 q)).trans (congrArg g23 (hg12 q))
    have hdiv : ∀ q : QM1, (g23.comp g12) (D1 q) = D3 ((gq23.comp gq12) q) := by
      intro q
      exact (congrArg g23 (hgD12 q)).trans (hgD23 (gq12 q))
    have hfrob : ∀ v : M1, (g23.comp g12) (F1 v) = F3 ((g23.comp g12) v) := by
      intro v
      exact (congrArg g23 (hgF12 v)).trans (hgF23 (g12 v))
    have hu := wittFiniteTargetOriginal_morphism_existsUnique_pair p k n hn hp
      l1 t1 l3 t3 M1 M3 QM1 QM3 e1 e3 hc1 hc3 U1 U3 D1 D3 F1 F3
      hoD1 hoF1 hoD3 hoF3 (g23.comp g12) (gq23.comp gq12) hcoe hdiv hfrob
    exact normalOriginalMorphismPair_composition A B σ P1 P2 P3 M1 M2 M3
      Q1 Q2 Q3 QM1 QM2 QM3 DU1 DU2 DU3 FU1 FU2 FU3 R1 R2 R3 RQ1 RQ2 RQ3
      g12 g23 gq12 gq23 fg12 fg23 fg13 h12 h23 h13 hu

end VasiuICM
