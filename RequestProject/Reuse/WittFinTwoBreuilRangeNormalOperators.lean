import RequestProject.Reuse.WittFinTwoBreuilRangeNormalCoordinates
import RequestProject.Reuse.WeakOriginalNormalOperators

/-! UNCOMPILED same-tuple reverse operator reconstruction. No group realization. -/
noncomputable section
namespace VasiuICM
universe uK uQ uI

theorem wittFinTwoBreuil_exists_rangeNormalOperators :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (Q : Type uQ) [AddCommGroup Q] [Module S Q]
      (ι : Type uI) (b : Module.Basis ι S Q) [Finite ι],
    letI := ringHomTensorAddCommGroup S S σ Q
    letI := ringHomTensorTargetModule S S σ Q
    ∀ (φ : Q →ₗ[S] ringHomTensorCarrier S S σ Q)
      (ht : Module.IsTorsionBy S
        (ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ) E),
    ∃ ψ : ringHomTensorCarrier S S σ Q →ₗ[S] Q,
    ∃ D : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier S S σ Q,
    ∃ F : ringHomTensorCarrier S S σ Q →ₛₗ[σ] ringHomTensorCarrier S S σ Q,
      (∀ q : Q, D (φ.rangeRestrict q) = ringHomTensorTmul S S σ Q 1 q) ∧
      (∀ v, F v = ringHomTensorTmul S S σ Q 1 (ψ v)) ∧
      (∀ (a : Ideal.span {E}) (v : ringHomTensorCarrier S S σ Q)
        (q : LinearMap.range φ), (q : ringHomTensorCarrier S S σ Q) = (a : S) • v →
        D q = wittFinTwoDividedFrobenius p k a • F v) ∧
      Submodule.span S (Set.range D) = ⊤ ∧
      ∃ hIP : Ideal.span {E} • (⊤ : Submodule S (ringHomTensorCarrier S S σ Q)) ≤ LinearMap.range φ,
        ht.module = originalSubmoduleQuotientModule S (ringHomTensorCarrier S S σ Q)
          (Ideal.span {E}) (LinearMap.range φ) hIP ∧
        ∃ r s : ℕ, ∃ e : ((Fin r → S) × (Fin s → S)) ≃ₗ[S] ringHomTensorCarrier S S σ Q,
          ∃ hc : (LinearMap.range φ).comap e.toLinearMap =
            LinearMap.range (idealNormalInclusion S (Ideal.span {E}) (Fin r) (Fin s)),
          ∃ U : ((Fin r → S) × (Fin s → S)) ≃ₗ[S] ((Fin r → S) × (Fin s → S)),
            (∀ q : LinearMap.range (idealNormalInclusion S (Ideal.span {E}) (Fin r) (Fin s)),
              e (idealNormalSubmoduleDivided S (Ideal.span {E}) σ
                (wittFinTwoDividedFrobenius p k) (Fin r) (Fin s) U q) =
                D (normalCoordinateSubmoduleEquiv S (ringHomTensorCarrier S S σ Q)
                  (Ideal.span {E}) (Fin r) (Fin s) (LinearMap.range φ) e hc q)) ∧
            (∀ v : (Fin r → S) × (Fin s → S),
              e (idealNormalFrobenius S σ (σ E) (Fin r) (Fin s) U v) = F (e v)) := by
  intro p _ k _ _ _ S E σ Q _ _ ι b _
  letI := ringHomTensorAddCommGroup S S σ Q
  letI := ringHomTensorTargetModule S S σ Q
  intro φ ht
  obtain ⟨ψ, D, F, hDread, hFread, hact, hspan, hIP, hmod, r, s, e, hc⟩ :=
    wittFinTwoBreuil_exists_rangeNormalCoordinates p k Q ι b φ ht
  let P := ringHomTensorCarrier S S σ Q
  let I : Ideal S := Ideal.span {E}
  let δ := wittFinTwoDividedFrobenius p k
  let D0 := normalCoordinateDivided S P I (Fin r) (Fin s) (LinearMap.range φ) e hc σ D
  let F0 := normalCoordinateFrobenius S P (Fin r) (Fin s) e σ F
  have ha := normalCoordinateOperators_ideal_action S P I (Fin r) (Fin s)
    (LinearMap.range φ) e hc σ δ D F hact
  have hd := normalCoordinateDivided_span S P I (Fin r) (Fin s)
    (LinearMap.range φ) e hc σ D hspan
  let U := idealNormalGivenAutomorphism S I σ (Fin r) (Fin s) δ D0 F0 ha hd
  have hr := idealNormalGivenOperators_recover S I σ (Fin r) (Fin s) δ D0 F0 ha hd
    (σ E) (wittFinTwoDividedFrobenius_relation p k)
    (principalIdealGenerator S E) (wittFinTwoDividedFrobenius_generator p k)
  refine ⟨ψ, D, F, hDread, hFread, hact, hspan, hIP, hmod, r, s, e, hc, U, ?_, ?_⟩
  · intro q
    exact (congrArg (fun f => e (f q)) hr.1).trans
      (normalCoordinateDivided_readback S P I (Fin r) (Fin s)
        (LinearMap.range φ) e hc σ D q)
  · intro v
    exact (congrArg (fun f => e (f v)) hr.2).trans
      (normalCoordinateFrobenius_readback S P (Fin r) (Fin s) e σ F v)

end VasiuICM
#print axioms VasiuICM.wittFinTwoBreuil_exists_rangeNormalOperators
