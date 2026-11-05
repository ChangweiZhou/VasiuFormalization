import RequestProject.Reuse.WittFinTwoWeakWindowChoiceCoherence
noncomputable section
namespace VasiuICM

example :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (J : Type*) (P : Type*) [AddCommGroup P] [Module S P]
      (Q : Submodule S P) (D : Q →ₛₗ[σ] P)
      (r s : J → ℕ)
      (e : ∀ i, ((Fin (r i) → S) × (Fin (s i) → S)) ≃ₗ[S] P)
      (O : ∀ i, PrincipalNormalOperators S (Fin (r i) → S) (Fin (s i) → S) E σ),
    let V := fun i => (Fin (r i) → S) × (Fin (s i) → S)
    let T := fun i => ringHomTensorCarrier S S σ (V i)
    letI : ∀ i, AddCommGroup (T i) := fun i => ringHomTensorAddCommGroup S S σ (V i)
    letI : ∀ i, Module S (T i) := fun i => ringHomTensorTargetModule S S σ (V i)
    let Ulin := fun i => principalNormalRepresentationLinearEquiv S (Fin (r i) → S) (Fin (s i) → S) E σ
      (wittPrincipalNormal_regular p k (Fin (s i) → S)) (O i)
      ((Pi.basisFun S (Fin (r i))).prod (Pi.basisFun S (Fin (s i))))
    let φ := fun i => (Ulin i).symm.toLinearMap.comp (principalNormalMap S (Fin (r i) → S) (Fin (s i) → S) E)
    let B := fun i => (Ulin i).trans (e i)
    ∀ (H : ∀ i, LinearMap.range (φ i) ≃ₗ[S] Q)
      (Drev : ∀ i, LinearMap.range (φ i) →ₛₗ[σ] T i),
    (∀ i q, (H i q : P) = B i (q : T i)) →
    (∀ i q, B i (Drev i q) = D (H i q)) →
    (∀ i v, Drev i ((φ i).rangeRestrict v) = ringHomTensorTmul S S σ (V i) 1 v) →
    ∃ c : ∀ i j, V i ≃ₗ[S] V j,
      (∀ i j v, ringHomTensorMap S S σ (V i) (V j) (c i j).toLinearMap (φ i v) = φ j (c i j v)) ∧
      (∀ i j z, B j (ringHomTensorMap S S σ (V i) (V j) (c i j).toLinearMap z) = B i z) ∧
      (∀ i j (hf : ∀ v, ringHomTensorMap S S σ (V i) (V j) (c i j).toLinearMap (φ i v) = φ j (c i j v)) q,
        H j (breuilRangeRestriction S σ (V i) (V j) (φ i) (φ j) (c i j).toLinearMap hf q) = H i q) ∧
      (∀ i, c i i = LinearEquiv.refl S (V i)) ∧
      (∀ i j, c j i = (c i j).symm) ∧
      (∀ i j k, c i k = (c i j).trans (c j k)) ∧
      (∀ i j (a : V i ≃ₗ[S] V j),
        (∀ v, ringHomTensorMap S S σ (V i) (V j) a.toLinearMap (φ i v) = φ j (a v)) →
        (∀ z, B j (ringHomTensorMap S S σ (V i) (V j) a.toLinearMap z) = B i z) →
        a = c i j) :=
  wittFinTwoWeakWindow_validChoices_exists_coherentFamily
end VasiuICM
