import RequestProject.Reuse.WittFinTwoWeakWindowChoiceIso
import RequestProject.Reuse.BreuilCrossFamilyComparisonNaturality

/-! UNCOMPILED private post-M1595 full-S cross-family comparison naturality.
Original reconstruction families are fixed inputs; only their unique comparison is chosen. -/
noncomputable section
namespace VasiuICM
universe uK uJ uP

theorem wittFinTwoWeakWindow_validFamilies_exists_naturalComparison :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (J : Type uJ) (P : J → Type uP) [∀ i, AddCommGroup (P i)] [∀ i, Module S (P i)]
      (Q : ∀ i, Submodule S (P i)) (D : ∀ i, Q i →ₛₗ[σ] P i)
      (r1 s1 r2 s2 : J → ℕ)
      (e1 : ∀ i, ((Fin (r1 i) → S) × (Fin (s1 i) → S)) ≃ₗ[S] P i)
      (e2 : ∀ i, ((Fin (r2 i) → S) × (Fin (s2 i) → S)) ≃ₗ[S] P i)
      (O1 : ∀ i, PrincipalNormalOperators S (Fin (r1 i) → S) (Fin (s1 i) → S) E σ)
      (O2 : ∀ i, PrincipalNormalOperators S (Fin (r2 i) → S) (Fin (s2 i) → S) E σ),
    let V1 := fun i => (Fin (r1 i) → S) × (Fin (s1 i) → S)
    let T1 := fun i => ringHomTensorCarrier S S σ (V1 i)
    letI : ∀ i, AddCommGroup (T1 i) := fun i => ringHomTensorAddCommGroup S S σ (V1 i)
    letI : ∀ i, Module S (T1 i) := fun i => ringHomTensorTargetModule S S σ (V1 i)
    let Ulin1 := fun i => principalNormalRepresentationLinearEquiv S (Fin (r1 i) → S) (Fin (s1 i) → S) E σ
      (wittPrincipalNormal_regular p k (Fin (s1 i) → S)) (O1 i)
      ((Pi.basisFun S (Fin (r1 i))).prod (Pi.basisFun S (Fin (s1 i))))
    let φ1 := fun i => (Ulin1 i).symm.toLinearMap.comp (principalNormalMap S (Fin (r1 i) → S) (Fin (s1 i) → S) E)
    let B1 := fun i => (Ulin1 i).trans (e1 i)
    let V2 := fun i => (Fin (r2 i) → S) × (Fin (s2 i) → S)
    let T2 := fun i => ringHomTensorCarrier S S σ (V2 i)
    letI : ∀ i, AddCommGroup (T2 i) := fun i => ringHomTensorAddCommGroup S S σ (V2 i)
    letI : ∀ i, Module S (T2 i) := fun i => ringHomTensorTargetModule S S σ (V2 i)
    let Ulin2 := fun i => principalNormalRepresentationLinearEquiv S (Fin (r2 i) → S) (Fin (s2 i) → S) E σ
      (wittPrincipalNormal_regular p k (Fin (s2 i) → S)) (O2 i)
      ((Pi.basisFun S (Fin (r2 i))).prod (Pi.basisFun S (Fin (s2 i))))
    let φ2 := fun i => (Ulin2 i).symm.toLinearMap.comp (principalNormalMap S (Fin (r2 i) → S) (Fin (s2 i) → S) E)
    let B2 := fun i => (Ulin2 i).trans (e2 i)
    ∀ (H1 : ∀ i, LinearMap.range (φ1 i) ≃ₗ[S] Q i)
      (H2 : ∀ i, LinearMap.range (φ2 i) ≃ₗ[S] Q i)
      (Drev1 : ∀ i, LinearMap.range (φ1 i) →ₛₗ[σ] T1 i)
      (Drev2 : ∀ i, LinearMap.range (φ2 i) →ₛₗ[σ] T2 i),
    (∀ i q, (H1 i q : P i) = B1 i (q : T1 i)) →
    (∀ i q, (H2 i q : P i) = B2 i (q : T2 i)) →
    (∀ i q, B1 i (Drev1 i q) = D i (H1 i q)) →
    (∀ i q, B2 i (Drev2 i q) = D i (H2 i q)) →
    (∀ i v, Drev1 i ((φ1 i).rangeRestrict v) = ringHomTensorTmul S S σ (V1 i) 1 v) →
    (∀ i v, Drev2 i ((φ2 i).rangeRestrict v) = ringHomTensorTmul S S σ (V2 i) 1 v) →
    let Valid := fun (i : J) (a : V1 i ≃ₗ[S] V2 i) =>
      (∀ v, ringHomTensorMap S S σ (V1 i) (V2 i) a.toLinearMap (φ1 i v) = φ2 i (a v)) ∧
      (∀ z, B2 i (ringHomTensorMap S S σ (V1 i) (V2 i) a.toLinearMap z) = B1 i z) ∧
      (∀ hf : ∀ v, ringHomTensorMap S S σ (V1 i) (V2 i) a.toLinearMap (φ1 i v) = φ2 i (a v),
        ∀ q, H2 i (breuilRangeRestriction S σ (V1 i) (V2 i) (φ1 i) (φ2 i) a.toLinearMap hf q) = H1 i q) ∧
      (∀ v, ringHomTensorMap S S σ (V2 i) (V1 i) a.symm.toLinearMap (φ2 i v) = φ1 i (a.symm v)) ∧
      (∀ z, B1 i (ringHomTensorMap S S σ (V2 i) (V1 i) a.symm.toLinearMap z) = B2 i z) ∧
      (∀ hf : ∀ v, ringHomTensorMap S S σ (V2 i) (V1 i) a.symm.toLinearMap (φ2 i v) = φ1 i (a.symm v),
        ∀ q, H1 i (breuilRangeRestriction S σ (V2 i) (V1 i) (φ2 i) (φ1 i) a.symm.toLinearMap hf q) = H2 i q)
    ∃ c : ∀ i, V1 i ≃ₗ[S] V2 i,
      (∀ i, Valid i (c i)) ∧
      (∀ i (a : V1 i ≃ₗ[S] V2 i), Valid i a → a = c i) ∧
    ∀ (i j : J) (g : P i →ₗ[S] P j)
      (f1 : V1 i →ₗ[S] V1 j) (f2 : V2 i →ₗ[S] V2 j),
    (∀ v, ringHomTensorMap S S σ (V1 i) (V1 j) f1 (φ1 i v) = φ1 j (f1 v)) →
    (∀ w, ringHomTensorMap S S σ (V2 i) (V2 j) f2 (φ2 i w) = φ2 j (f2 w)) →
    (∀ z, B1 j (ringHomTensorMap S S σ (V1 i) (V1 j) f1 z) = g (B1 i z)) →
    (∀ z, B2 j (ringHomTensorMap S S σ (V2 i) (V2 j) f2 z) = g (B2 i z)) →
    (c j).toLinearMap.comp f1 = f2.comp (c i).toLinearMap := by
  classical
  intro p _ k _ _ _ S E σ J P _ _ Q D r1 s1 r2 s2 e1 e2 O1 O2
  intro V1 T1
  letI : ∀ i, AddCommGroup (T1 i) := fun i => ringHomTensorAddCommGroup S S σ (V1 i)
  letI : ∀ i, Module S (T1 i) := fun i => ringHomTensorTargetModule S S σ (V1 i)
  intro Ulin1 φ1 B1
  intro V2 T2
  letI : ∀ i, AddCommGroup (T2 i) := fun i => ringHomTensorAddCommGroup S S σ (V2 i)
  letI : ∀ i, Module S (T2 i) := fun i => ringHomTensorTargetModule S S σ (V2 i)
  intro Ulin2 φ2 B2
  intro H1 H2 Drev1 Drev2 hcoe1 hcoe2 hD1 hD2 hread1 hread2 Valid
  have hpoint (i : J) : ∃! a : V1 i ≃ₗ[S] V2 i, Valid i a :=
    wittFinTwoWeakWindow_validComparisons_existsUnique_iso p k (P i) (Q i) (D i)
      (r1 i) (s1 i) (r2 i) (s2 i) (e1 i) (e2 i) (O1 i) (O2 i)
      (H1 i) (H2 i) (Drev1 i) (Drev2 i)
      (hcoe1 i) (hcoe2 i) (hD1 i) (hD2 i) (hread1 i) (hread2 i)
  choose c hc using fun i => (hpoint i).exists
  have hinj2 (i : J) : Function.Injective (φ2 i) :=
    (Ulin2 i).symm.injective.comp (principalNormalMap_injective S (Fin (r2 i) → S) (Fin (s2 i) → S) E
      (wittPrincipalNormal_regular p k (Fin (s2 i) → S)))
  refine ⟨c, hc, ?_, ?_⟩
  · intro i a ha
    exact (hpoint i).unique ha (hc i)
  · exact breuilCrossFamilyComparison_naturality S σ J V1 V2 P φ1 φ2 B1 B2 c hinj2
      (fun i => (hc i).1) (fun i => (hc i).2.1)

end VasiuICM
#print axioms VasiuICM.wittFinTwoWeakWindow_validFamilies_exists_naturalComparison
