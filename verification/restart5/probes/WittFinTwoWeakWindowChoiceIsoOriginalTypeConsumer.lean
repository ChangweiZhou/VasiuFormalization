import RequestProject.Reuse.WittFinTwoWeakWindowChoiceIso
noncomputable section
namespace VasiuICM

example :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (P : Type*) [AddCommGroup P] [Module S P]
      (Q : Submodule S P) (D : Q →ₛₗ[σ] P)
      (r1 s1 r2 s2 : ℕ)
      (e1 : ((Fin r1 → S) × (Fin s1 → S)) ≃ₗ[S] P)
      (e2 : ((Fin r2 → S) × (Fin s2 → S)) ≃ₗ[S] P)
      (O1 : PrincipalNormalOperators S (Fin r1 → S) (Fin s1 → S) E σ)
      (O2 : PrincipalNormalOperators S (Fin r2 → S) (Fin s2 → S) E σ),
    let V1 := (Fin r1 → S) × (Fin s1 → S)
    letI := ringHomTensorAddCommGroup S S σ V1
    letI := ringHomTensorTargetModule S S σ V1
    let Ulin1 := principalNormalRepresentationLinearEquiv S (Fin r1 → S) (Fin s1 → S) E σ
      (wittPrincipalNormal_regular p k (Fin s1 → S)) O1
      ((Pi.basisFun S (Fin r1)).prod (Pi.basisFun S (Fin s1)))
    let φ1 := Ulin1.symm.toLinearMap.comp (principalNormalMap S (Fin r1 → S) (Fin s1 → S) E)
    let B1 := Ulin1.trans e1
    let V2 := (Fin r2 → S) × (Fin s2 → S)
    letI := ringHomTensorAddCommGroup S S σ V2
    letI := ringHomTensorTargetModule S S σ V2
    let Ulin2 := principalNormalRepresentationLinearEquiv S (Fin r2 → S) (Fin s2 → S) E σ
      (wittPrincipalNormal_regular p k (Fin s2 → S)) O2
      ((Pi.basisFun S (Fin r2)).prod (Pi.basisFun S (Fin s2)))
    let φ2 := Ulin2.symm.toLinearMap.comp (principalNormalMap S (Fin r2 → S) (Fin s2 → S) E)
    let B2 := Ulin2.trans e2
    ∀ (H1 : LinearMap.range φ1 ≃ₗ[S] Q)
      (H2 : LinearMap.range φ2 ≃ₗ[S] Q)
      (Drev1 : LinearMap.range φ1 →ₛₗ[σ] ringHomTensorCarrier S S σ V1)
      (Drev2 : LinearMap.range φ2 →ₛₗ[σ] ringHomTensorCarrier S S σ V2),
    (∀ q, (H1 q : P) = B1 (q : ringHomTensorCarrier S S σ V1)) →
    (∀ q, (H2 q : P) = B2 (q : ringHomTensorCarrier S S σ V2)) →
    (∀ q, B1 (Drev1 q) = D (H1 q)) →
    (∀ q, B2 (Drev2 q) = D (H2 q)) →
    (∀ v, Drev1 (φ1.rangeRestrict v) = ringHomTensorTmul S S σ V1 1 v) →
    (∀ v, Drev2 (φ2.rangeRestrict v) = ringHomTensorTmul S S σ V2 1 v) →
    ∃! a : V1 ≃ₗ[S] V2,
      (∀ v, ringHomTensorMap S S σ V1 V2 a.toLinearMap (φ1 v) = φ2 (a v)) ∧
      (∀ z, B2 (ringHomTensorMap S S σ V1 V2 a.toLinearMap z) = B1 z) ∧
      (∀ hf : ∀ v, ringHomTensorMap S S σ V1 V2 a.toLinearMap (φ1 v) = φ2 (a v),
        ∀ q, H2 (breuilRangeRestriction S σ V1 V2 φ1 φ2 a.toLinearMap hf q) = H1 q) ∧
      (∀ w, ringHomTensorMap S S σ V2 V1 a.symm.toLinearMap (φ2 w) = φ1 (a.symm w)) ∧
      (∀ z, B1 (ringHomTensorMap S S σ V2 V1 a.symm.toLinearMap z) = B2 z) ∧
      (∀ hf : ∀ w, ringHomTensorMap S S σ V2 V1 a.symm.toLinearMap (φ2 w) = φ1 (a.symm w),
        ∀ q, H1 (breuilRangeRestriction S σ V2 V1 φ2 φ1 a.symm.toLinearMap hf q) = H2 q) :=
  wittFinTwoWeakWindow_validComparisons_existsUnique_iso
end VasiuICM
