import RequestProject.Reuse.PrincipalIdealNormalOperatorAdapter
import RequestProject.Reuse.PrincipalNormalBreuilCokernelBasis
import RequestProject.Reuse.WittCoordinatePrincipalWindowNormalOperators
import Mathlib.LinearAlgebra.Basis.Prod

/-! UNCOMPILED: actual principal source frame S/J^n, not enlarged restricted-Witt target.
Uses original normal decomposition and original D/F laws. No recovery automorphism. -/
noncomputable section
namespace VasiuICM
open scoped Pointwise
universe uK uP uL uT

theorem wittCoordinatePrincipalWindow_exists_breuilCokernel :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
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
  ∀ (P : Type uP) (L : Type uL) (T : Type uT)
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
            (ringHomTensorCarrier A A σ ((Fin r → A) × (Fin s → A)) ⧸ LinearMap.range φ) := by
  intro p _ k _ _ _ n hn S J A E I σ δ P L T _ _ _ _ _ _ _ _ Q d hQ D F hact hD
  letI : CommRing A := inferInstance
  letI : Semiring A := inferInstance
  obtain ⟨r, s, e, hc⟩ :=
    wittCoordinatePrincipalNormal_exists_coordinatePresentation p k n hn P L T Q d hQ
  letI : AddCommGroup ((Fin r → A) × (Fin s → A)) := inferInstance
  letI : Module A ((Fin r → A) × (Fin s → A)) := inferInstance
  let D0 := normalCoordinateDivided A P I (Fin r) (Fin s) Q e hc σ D
  let F0 := normalCoordinateFrobenius A P (Fin r) (Fin s) e σ F
  have hδ : δ (principalIdealGenerator A E) = 1 :=
    regularPrincipalDividedFrobenius_generator A E
      (wittCoordinateQuotient_relation_regular p k n) σ
  let O := principalOperatorsOfIdealNormal A (Fin r) (Fin s) E σ δ D0 F0 hδ
    (normalCoordinateOperators_ideal_action A P I (Fin r) (Fin s) Q e hc σ δ D F hact)
    (normalCoordinateDivided_span A P I (Fin r) (Fin s) Q e hc σ D hD)
  have hreg : IsSMulRegular (Fin s → A) E :=
    Module.Flat.isSMulRegular_of_isRegular (wittCoordinateQuotient_relation_regular p k n)
  refine ⟨r, s, e, hc, hreg, O, ?_, ?_, ?_, ?_⟩
  · intro q
    exact normalCoordinateSubmoduleEquiv_coe A P I (Fin r) (Fin s) Q e hc
      (principalIdealNormalHodgeEquiv A (Fin r) (Fin s) E q)
  · intro q
    exact normalCoordinateDivided_readback A P I (Fin r) (Fin s) Q e hc σ D
      (principalIdealNormalHodgeEquiv A (Fin r) (Fin s) E q)
  · intro v
    exact normalCoordinateFrobenius_readback A P (Fin r) (Fin s) e σ F v
  · exact principalNormalOperators_exists_breuilPair_cokernel_basis
      A (Fin r → A) (Fin s → A) E σ hreg O
      (Fin r ⊕ Fin s) ((Pi.basisFun A (Fin r)).prod (Pi.basisFun A (Fin s)))
      (Fin s) (Pi.basisFun A (Fin s))

end VasiuICM
#print axioms VasiuICM.wittCoordinatePrincipalWindow_exists_breuilCokernel
