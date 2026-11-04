import RequestProject.Reuse.WittCoordinatePrincipalWindowBreuilCokernel
noncomputable section
namespace VasiuICM
open scoped Pointwise
example :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    (n : ℕ) (hn : 1 ≤ n),
  let S := MvPowerSeries (Fin 2) (WittVector p k)
  let J : Ideal S := Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
  let A := S ⧸ J^n
  letI : CommRing A := inferInstance
  letI : Semiring A := inferInstance
  let E : A := Ideal.Quotient.mk (J^n) ((p : S) - MvPowerSeries.X (0 : Fin 2))
  let I : Ideal A := Ideal.span {E}
  let σ := wittCoordinateQuotientFrobenius p k n
  let δ := (wittCoordinateQuotientFrameData p k n).divided
  ∀ (P : Type*) (L : Type*) (T : Type*)
    [AddCommGroup P] [Module A P] [AddCommGroup L] [Module A L]
    [AddCommGroup T] [Module A T] [Module.Finite A P] [Module.Projective A P]
    (Q : Submodule A P) (d : (L × T) ≃ₗ[A] P),
    Q = ((⊤ : Submodule A L).prod (I • (⊤ : Submodule A T))).map d.toLinearMap →
    ∀ (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
    (∀ (a : I) (v : P) (q : Q), (q : P) = (a : A) • v → D q = δ a • F v) →
    Submodule.span A (Set.range D) = ⊤ →
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
    ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
    ∃ hreg : IsSMulRegular (Fin s → A) E,
    ∃ O : PrincipalNormalOperators A (Fin r → A) (Fin s → A) E σ,
    let qE := (principalIdealNormalHodgeEquiv A (Fin r) (Fin s) E).trans
      (normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc)
    (∀ q, (qE q : P) = e q.val) ∧
    (∀ q, e (O.divided q) = D (qE q)) ∧
    (∀ v, e (O.frobenius v) = F (e v)) ∧
    let b := (Pi.basisFun A (Fin r)).prod (Pi.basisFun A (Fin s))
    letI := ringHomTensorAddCommGroup A A σ ((Fin r → A) × (Fin s → A))
    letI := ringHomTensorTargetModule A A σ ((Fin r → A) × (Fin s → A))
    let U := principalNormalRepresentationLinearEquiv A (Fin r → A) (Fin s → A) E σ hreg O b
    ∃ (φ : ((Fin r → A) × (Fin s → A)) →ₗ[A] ringHomTensorCarrier A A σ ((Fin r → A) × (Fin s → A)))
      (ψ : ringHomTensorCarrier A A σ ((Fin r → A) × (Fin s → A)) →ₗ[A] ((Fin r → A) × (Fin s → A))),
      ψ.comp φ = E • (LinearMap.id : ((Fin r → A) × (Fin s → A)) →ₗ[A] ((Fin r → A) × (Fin s → A))) ∧
      φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier A A σ ((Fin r → A) × (Fin s → A)) →ₗ[A]
        ringHomTensorCarrier A A σ ((Fin r → A) × (Fin s → A))) ∧
      Function.Injective φ ∧
      (∀ q : LinearMap.range (principalNormalMap A (Fin r → A) (Fin s → A) E),
        φ ((principalNormalCoordinateEquiv A (Fin r → A) (Fin s → A) E hreg).symm q) = U.symm q.val) ∧
      ∃ ht : Module.IsTorsionBy A
        (ringHomTensorCarrier A A σ ((Fin r → A) × (Fin s → A)) ⧸ LinearMap.range φ) E,
      letI := ht.module
      ∃ C : (ringHomTensorCarrier A A σ ((Fin r → A) × (Fin s → A)) ⧸ LinearMap.range φ)
        ≃ₗ[A ⧸ Ideal.span {E}] QuotSMulTop E (Fin s → A),
        (∀ z : ringHomTensorCarrier A A σ ((Fin r → A) × (Fin s → A)),
          C (Submodule.Quotient.mk z) =
            (Submodule.Quotient.mk (U z).2 : QuotSMulTop E (Fin s → A))) ∧
        ∃ β : Module.Basis (Fin s) (A ⧸ Ideal.span {E})
          (ringHomTensorCarrier A A σ ((Fin r → A) × (Fin s → A)) ⧸ LinearMap.range φ),
          (∀ i, β i = Submodule.Quotient.mk (U.symm (0, (Pi.basisFun A (Fin s)) i))) ∧
          Module.Finite (A ⧸ Ideal.span {E})
            (ringHomTensorCarrier A A σ ((Fin r → A) × (Fin s → A)) ⧸ LinearMap.range φ) ∧
          Module.Free (A ⧸ Ideal.span {E})
            (ringHomTensorCarrier A A σ ((Fin r → A) × (Fin s → A)) ⧸ LinearMap.range φ) :=
  wittCoordinatePrincipalWindow_exists_breuilCokernel
end VasiuICM
