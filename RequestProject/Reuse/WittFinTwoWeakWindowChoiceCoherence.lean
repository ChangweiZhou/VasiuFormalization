import RequestProject.Reuse.BreuilWindowComparisonChoiceCoherence
import RequestProject.Reuse.PrincipalNormalRepresentationInverse
import RequestProject.Reuse.WittPrincipalNormalFrobenius
import Mathlib.LinearAlgebra.Basis.Prod

/-! UNCOMPILED private post-M1595 choice-index coherence over one actual full-S window.
Supplied valid outputs remain fixed; no reconstruction or coherence premise. -/
noncomputable section
namespace VasiuICM
universe uK uJ uP

theorem wittFinTwoWeakWindow_validChoices_exists_coherentFamily :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (J : Type uJ) (P : Type uP) [AddCommGroup P] [Module S P]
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
        a = c i j) := by
  intro p _ k _ _ _ S E σ J P _ _ Q D r s e O V T
  letI : ∀ i, AddCommGroup (T i) := fun i => ringHomTensorAddCommGroup S S σ (V i)
  letI : ∀ i, Module S (T i) := fun i => ringHomTensorTargetModule S S σ (V i)
  intro Ulin φ B H Drev hcoe hD hread
  have hinj (i : J) : Function.Injective (φ i) :=
    (Ulin i).symm.injective.comp (principalNormalMap_injective S (Fin (r i) → S) (Fin (s i) → S) E
      (wittPrincipalNormal_regular p k (Fin (s i) → S)))
  obtain ⟨c, hp, hn, hH, hid, hsymm, hcomp⟩ :=
    breuilWindowComparisons_exists_coherentFamily S σ J V P φ Drev Q D B H hcoe hD hinj hread
  refine ⟨c, hp, hn, hH, hid, hsymm, hcomp, ?_⟩
  intro i j a ha hna
  apply LinearEquiv.ext
  intro v
  apply hinj j
  apply (B j).injective
  rw [← ha, hna, ← hp i j, hn i j]

end VasiuICM
#print axioms VasiuICM.wittFinTwoWeakWindow_validChoices_exists_coherentFamily
