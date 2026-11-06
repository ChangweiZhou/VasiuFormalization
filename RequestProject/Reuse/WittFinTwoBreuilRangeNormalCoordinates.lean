import RequestProject.Reuse.WittFinTwoBreuilCokernelResidueBasis
import RequestProject.Reuse.BreuilRangeWindowOperators
import RequestProject.Reuse.OriginalWeakHodgeNormalCoordinates

/-! UNCOMPILED actual range-window operators with produced normal Hodge coordinates.
The quotient-action alignment is proved, not assumed. No group realization. -/
noncomputable section
namespace VasiuICM
universe uK uQ uI

theorem wittFinTwoBreuil_exists_rangeNormalCoordinates :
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
          (LinearMap.range φ).comap e.toLinearMap =
            LinearMap.range (idealNormalInclusion S (Ideal.span {E}) (Fin r) (Fin s)) := by
  intro p _ k _ _ _ S E σ Q _ _ ι b _
  letI := ringHomTensorAddCommGroup S S σ Q
  letI := ringHomTensorTargetModule S S σ Q
  intro φ ht
  let P := ringHomTensorCarrier S S σ Q
  letI : IsDomain S := wittFinTwo_isDomain p k
  obtain ⟨ψ, D, F, hpair, hpair', hDread, hFread, hcontain, hact, hspan⟩ :=
    breuilCokernel_exists_rangeWindowOperators S Q ι b E
      (wittFinTwoRelation_ne_zero p k) σ φ ht
  have hIP : Ideal.span {E} • (⊤ : Submodule S P) ≤ LinearMap.range φ := by
    apply Submodule.smul_le.mpr
    intro a ha v hv
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha
    rw [hc, mul_smul]
    exact hcontain (c • v)
  have hmod : ht.module = originalSubmoduleQuotientModule S P
      (Ideal.span {E}) (LinearMap.range φ) hIP := by
    apply Module.ext'
    intro a z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  have hquot := wittFinTwoBreuilCokernel_exists_nativeResidueBasis p k Q ι b φ ht
  obtain ⟨rank, hbquot, hfinite, hfree⟩ := hquot
  let bp := b.map (ringHomTensorBasisEquiv S σ Q b).symm
  letI : Module.Finite S P := Module.Finite.of_basis bp
  letI : Module.Free S P := Module.Free.of_basis bp
  letI : Module.Projective S P := inferInstance
  have hproj : (letI := originalSubmoduleQuotientModule S P (Ideal.span {E}) (LinearMap.range φ) hIP;
    Module.Projective (S ⧸ Ideal.span {E}) (P ⧸ LinearMap.range φ)) := by
    rw [← hmod]
    letI := ht.module
    letI := hfree
    infer_instance
  have hI : Ideal.span {E} ≤ Ring.jacobson S :=
    le_sup_left.trans (wittFinTwoRelation_prime_le_jacobson p k)
  obtain ⟨r, s, e, hc⟩ := originalWeakHodge_exists_normalCoordinates S P
    (Ideal.span {E}) hI (LinearMap.range φ) hIP hproj
  refine ⟨ψ, D, F, hDread, hFread, ?_, hspan, hIP, hmod, r, s, e, hc⟩
  exact hact

end VasiuICM
#print axioms VasiuICM.wittFinTwoBreuil_exists_rangeNormalCoordinates
