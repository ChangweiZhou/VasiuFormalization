import RequestProject.Reuse.WittFinTwoDividedFrobenius
import RequestProject.Reuse.BreuilRangeWindowOperators
import RequestProject.Reuse.BreuilRangeWindowMorphism

/-! UNCOMPILED full-S range-window morphism producer. Operators are fixed before morphisms. -/
noncomputable section
namespace VasiuICM
universe uK uQ uR uI uJ

theorem wittBreuil_exists_rangeWindowMorphism :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (Q : Type uQ) [AddCommGroup Q] [Module S Q]
      (R : Type uR) [AddCommGroup R] [Module S R]
      (ι : Type uI) (b : Module.Basis ι S Q) [Finite ι]
      (κ : Type uJ) (b' : Module.Basis κ S R) [Finite κ],
    letI := ringHomTensorAddCommGroup S S σ Q
    letI := ringHomTensorTargetModule S S σ Q
    letI := ringHomTensorAddCommGroup S S σ R
    letI := ringHomTensorTargetModule S S σ R
    ∀ (φ : Q →ₗ[S] ringHomTensorCarrier S S σ Q)
      (φ' : R →ₗ[S] ringHomTensorCarrier S S σ R)
      (ht : Module.IsTorsionBy S (ringHomTensorCarrier S S σ Q ⧸ LinearMap.range φ) E)
      (ht' : Module.IsTorsionBy S (ringHomTensorCarrier S S σ R ⧸ LinearMap.range φ') E),
    ∃ ψ : ringHomTensorCarrier S S σ Q →ₗ[S] Q,
    ∃ ψ' : ringHomTensorCarrier S S σ R →ₗ[S] R,
    ∃ D : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier S S σ Q,
    ∃ F : ringHomTensorCarrier S S σ Q →ₛₗ[σ] ringHomTensorCarrier S S σ Q,
    ∃ D' : LinearMap.range φ' →ₛₗ[σ] ringHomTensorCarrier S S σ R,
    ∃ F' : ringHomTensorCarrier S S σ R →ₛₗ[σ] ringHomTensorCarrier S S σ R,
      (φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier S S σ Q →ₗ[S] ringHomTensorCarrier S S σ Q) ∧
       ψ.comp φ = E • (LinearMap.id : Q →ₗ[S] Q) ∧
       (∀ q : Q, D (φ.rangeRestrict q) = ringHomTensorTmul S S σ Q 1 q) ∧
       (∀ z, F z = ringHomTensorTmul S S σ Q 1 (ψ z)) ∧
       (∀ z : ringHomTensorCarrier S S σ Q, E • z ∈ LinearMap.range φ) ∧
       (∀ (a : Ideal.span {E}) (v : ringHomTensorCarrier S S σ Q)
         (q : LinearMap.range φ), (q : ringHomTensorCarrier S S σ Q) = (a : S) • v →
         D q = wittFinTwoDividedFrobenius p k a • F v) ∧
       Submodule.span S (Set.range D) = ⊤) ∧
      (φ'.comp ψ' = E • (LinearMap.id : ringHomTensorCarrier S S σ R →ₗ[S] ringHomTensorCarrier S S σ R) ∧
       ψ'.comp φ' = E • (LinearMap.id : R →ₗ[S] R) ∧
       (∀ q : R, D' (φ'.rangeRestrict q) = ringHomTensorTmul S S σ R 1 q) ∧
       (∀ z, F' z = ringHomTensorTmul S S σ R 1 (ψ' z)) ∧
       (∀ z : ringHomTensorCarrier S S σ R, E • z ∈ LinearMap.range φ') ∧
       (∀ (a : Ideal.span {E}) (v : ringHomTensorCarrier S S σ R)
         (q : LinearMap.range φ'), (q : ringHomTensorCarrier S S σ R) = (a : S) • v →
         D' q = wittFinTwoDividedFrobenius p k a • F' v) ∧
       Submodule.span S (Set.range D') = ⊤) ∧
      (∀ f : Q →ₗ[S] R,
        let fσ := ringHomTensorMap S S σ Q R f;
        (∀ q, fσ (φ q) = φ' (f q)) →
          (∀ z, f (ψ z) = ψ' (fσ z)) ∧
          ∃ h : LinearMap.range φ →ₗ[S] LinearMap.range φ',
            (∀ q, (h q : ringHomTensorCarrier S S σ R) = fσ (q : ringHomTensorCarrier S S σ Q)) ∧
            (∀ q, h (φ.rangeRestrict q) = φ'.rangeRestrict (f q)) ∧
            (∀ q, fσ (D q) = D' (h q)) ∧
            (∀ z, fσ (F z) = F' (fσ z))) := by
  intro p _ k _ _ _ S E σ Q _ _ R _ _ ι b _ κ b' _
  letI := ringHomTensorAddCommGroup S S σ Q
  letI := ringHomTensorTargetModule S S σ Q
  letI := ringHomTensorAddCommGroup S S σ R
  letI := ringHomTensorTargetModule S S σ R
  intro φ φ' ht ht'
  letI : IsDomain S := wittFinTwo_isDomain p k
  obtain ⟨ψ, D, F, hp, hpback, hD, hF, hcontain, hact, hspan⟩ :=
    breuilCokernel_exists_rangeWindowOperators S Q ι b E (wittFinTwoRelation_ne_zero p k) σ φ ht
  obtain ⟨ψ', D', F', hp', hpback', hD', hF', hcontain', hact', hspan'⟩ :=
    breuilCokernel_exists_rangeWindowOperators S R κ b' E (wittFinTwoRelation_ne_zero p k) σ φ' ht'
  have hinj := (breuilCokernel_existsUnique_reversePair S R κ b' E
    (wittFinTwoRelation_ne_zero p k) σ φ' (fun z => ht' (x := z))).1
  refine ⟨ψ, ψ', D, F, D', F', ?_, ?_, ?_⟩
  · exact ⟨hp, hpback, hD, hF, hcontain, hact, hspan⟩
  · exact ⟨hp', hpback', hD', hF', hcontain', hact', hspan'⟩
  · intro f fσ hφ
    exact breuilRangeWindow_morphismSquares S σ E Q R φ ψ φ' ψ' D F D' F' f
      hinj (fun z => LinearMap.congr_fun hp z) (fun z => LinearMap.congr_fun hp' z)
      hD hD' hF hF' hφ

end VasiuICM
#print axioms VasiuICM.wittBreuil_exists_rangeWindowMorphism
