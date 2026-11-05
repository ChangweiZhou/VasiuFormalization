import RequestProject.Reuse.WindowAdditiveOperatorCokernel
import RequestProject.Reuse.WittFinTwoDividedFrobenius
import RequestProject.Reuse.BreuilRangeWindowOperators

/-! Original Breuil generators present the additive divided-operator cokernel of the constructed range window. -/
noncomputable section
namespace VasiuICM
universe uA uQ uK uI

/-- The original Breuil carrier supplies additive relations 1 tensor q minus phi(q). -/
def breuilAdditiveRelation
    (A : Type uA) [CommRing A] (σ : A →+* A)
    (Q : Type uQ) [AddCommGroup Q] [Module A Q] :
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    (Q →ₗ[A] ringHomTensorCarrier A A σ Q) → (Q →+ ringHomTensorCarrier A A σ Q) := by
  letI := ringHomTensorAddCommGroup A A σ Q
  letI := ringHomTensorTargetModule A A σ Q
  intro φ
  exact (ringHomTensorSemilinear A A σ Q (ringHomTensorCarrier A A σ Q)
    LinearMap.id).toAddMonoidHom - φ.toAddMonoidHom

/-- There is no changed tensor action or replacement of the original Breuil map. -/
theorem breuilAdditiveRelation_apply
    (A : Type uA) [CommRing A] (σ : A →+* A)
    (Q : Type uQ) [AddCommGroup Q] [Module A Q] :
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    ∀ (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q) (q : Q),
      breuilAdditiveRelation A σ Q φ q = ringHomTensorTmul A A σ Q 1 q - φ q := by
  letI := ringHomTensorAddCommGroup A A σ Q
  letI := ringHomTensorTargetModule A A σ Q
  intro φ q
  rfl

/-- The native range-window readback determines its entire additive relation subgroup. -/
theorem breuilRangeWindow_additiveRelation_range
    (A : Type uA) [CommRing A] (σ : A →+* A)
    (Q : Type uQ) [AddCommGroup Q] [Module A Q] :
    letI := ringHomTensorAddCommGroup A A σ Q
    letI := ringHomTensorTargetModule A A σ Q
    ∀ (φ : Q →ₗ[A] ringHomTensorCarrier A A σ Q)
      (D : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier A A σ Q),
      (∀ q, D (φ.rangeRestrict q) = ringHomTensorTmul A A σ Q 1 q) →
      (windowAdditiveDifferential (LinearMap.range φ) D).range =
        (breuilAdditiveRelation A σ Q φ).range := by
  letI := ringHomTensorAddCommGroup A A σ Q
  letI := ringHomTensorTargetModule A A σ Q
  intro φ D hD
  apply le_antisymm
  · rintro x ⟨q, rfl⟩
    obtain ⟨a, ha⟩ := q.property
    have hq : φ.rangeRestrict a = q := Subtype.ext ha
    refine ⟨a, ?_⟩
    simp only [← hq, windowAdditiveDifferential_apply, hD, breuilAdditiveRelation_apply]
    rfl

  · rintro x ⟨q, rfl⟩
    refine ⟨φ.rangeRestrict q, ?_⟩
    simp only [windowAdditiveDifferential_apply, hD, breuilAdditiveRelation_apply]
    rfl


/-- Actual full-S range-window operators retain their axioms and yield the original-generator presentation. -/
theorem wittBreuil_exists_additiveRangePresentation :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (Q : Type uQ) [AddCommGroup Q] [Module S Q]
      (ι : Type uI) (b : Module.Basis ι S Q) [Finite ι],
    letI := ringHomTensorAddCommGroup S S σ Q
    letI := ringHomTensorTargetModule S S σ Q
    ∀ (φ : Q →ₗ[S] ringHomTensorCarrier S S σ Q)
      (ht : Module.IsTorsionBy S (ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ) E),
    ∃ ψ : ringHomTensorCarrier S S σ Q →ₗ[S] Q,
    ∃ D : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier S S σ Q,
    ∃ F : ringHomTensorCarrier S S σ Q →ₛₗ[σ] ringHomTensorCarrier S S σ Q,
      φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier S S σ Q →ₗ[S] ringHomTensorCarrier S S σ Q) ∧
      ψ.comp φ = E • (LinearMap.id : Q →ₗ[S] Q) ∧
      (∀ q : Q, D (φ.rangeRestrict q) = ringHomTensorTmul S S σ Q 1 q) ∧
      (∀ z, F z = ringHomTensorTmul S S σ Q 1 (ψ z)) ∧
      (∀ z : ringHomTensorCarrier S S σ Q, E • z ∈ LinearMap.range φ) ∧
      (∀ (a : Ideal.span {E}) (v : ringHomTensorCarrier S S σ Q)
        (q : LinearMap.range φ), (q : ringHomTensorCarrier S S σ Q) = (a : S) • v →
        D q = wittFinTwoDividedFrobenius p k a • F v) ∧
      Submodule.span S (Set.range D) = ⊤ ∧
      (∀ q : Q, windowAdditiveDifferential (LinearMap.range φ) D (φ.rangeRestrict q) =
        ringHomTensorTmul S S σ Q 1 q - φ q) ∧
      (windowAdditiveDifferential (LinearMap.range φ) D).range =
        (breuilAdditiveRelation S σ Q φ).range := by
  intro p _ k _ _ _ S E σ Q _ _ ι b _
  letI := ringHomTensorAddCommGroup S S σ Q
  letI := ringHomTensorTargetModule S S σ Q
  intro φ ht
  letI : IsDomain S := wittFinTwo_isDomain p k
  obtain ⟨ψ, D, F, hp, hpback, hD, hF, hcontain, hact, hspan⟩ :=
    breuilCokernel_exists_rangeWindowOperators S Q ι b E (wittFinTwoRelation_ne_zero p k) σ φ ht
  refine ⟨ψ, D, F, hp, hpback, hD, hF, hcontain, hact, hspan, ?_, ?_⟩
  · intro q
    simp only [windowAdditiveDifferential_apply, hD]
    rfl

  · exact breuilRangeWindow_additiveRelation_range S σ Q φ D hD
end VasiuICM
