import RequestProject.Vasiu.OriginalAffineFrameSectionQuotient
import RequestProject.Vasiu.IdentityDivisorExactSequence
import RequestProject.Vasiu.IdentityDivisorNumerator

/-! Paired-frame readback on a SUPPLIED regular Cartier chart. The actual
sheaf cokernel section is read by evaluating its original divisor lift on
the literal ideal-power section; no whole-chart generator is asserted.
Construction follows IdentityChartPrincipalPartsQuotient, original baseline
blob cc529c0c0c384912d16f6db43e8ae3febd7a82f1, with pairing data retained
and unrelated coordinate/pushforward imports omitted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem identityPrincipalParts_paired_local_readback
    {S : Scheme.{u}} (A : AbelianSchemeCore S)
    (U : A.carrier.affineOpens) (τ : Γ(A.carrier,U.1))
    (hτ : τ ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {τ}) (n : ℕ) :
    ∃ ξ : Γ((A.one.ker ^ n).toModules,U.1),
      Scheme.Modules.IsFrameOn ξ U.1 ∧
      Scheme.Modules.Hom.app (A.one.ker ^ n).toModulesι U.1 ξ = τ ^ n ∧
      ∃ η : Γ(A.identityDivisorModule n,U.1),
        Scheme.Modules.IsFrameOn η U.1 ∧
        Scheme.Modules.localHomEval η ξ = (1 : Γ(A.carrier,U.1)) ∧
        Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U.1
          (1 : Γ(A.carrier,U.1)) = (τ ^ n) • η ∧
        ∃ E : Γ(A.identityPrincipalPartsModule n,U.1) ≃ₗ[Γ(A.carrier,U.1)]
          (Γ(A.carrier,U.1) ⧸ Ideal.span {τ ^ n}),
          ∀ a : Γ(A.identityDivisorModule n,U.1),
            E (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1 a) =
              Ideal.Quotient.mk (Ideal.span {τ ^ n}) (Scheme.Modules.localHomEval a ξ) := by
  have hpow : (A.one.ker ^ n).ideal U = Ideal.span {τ ^ n} := by
    change (A.one.ker.ideal U) ^ n = _
    rw [hI, Ideal.span_singleton_pow]
  let ξ := (A.one.ker ^ n).regularEquationSection U (τ ^ n) hpow
  have hξ : Scheme.Modules.IsFrameOn ξ U.1 :=
    (A.one.ker ^ n).isFrameOn_regularEquationSection U
      ((nonZeroDivisors Γ(A.carrier,U.1)).pow_mem hτ n) hpow
  have hinc : Scheme.Modules.Hom.app (A.one.ker ^ n).toModulesι U.1 ξ = τ ^ n :=
    (A.one.ker ^ n).toModulesι_regularEquationSection U (τ ^ n) hpow
  let η : Γ(A.identityDivisorModule n,U.1) := Scheme.Modules.dualFrame ξ hξ
  have hη : Scheme.Modules.IsFrameOn η U.1 := Scheme.Modules.isFrameOn_dualFrame ξ hξ
  have hcan : Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U.1
      (1 : Γ(A.carrier,U.1)) = (τ ^ n) • η := by
    change Scheme.Modules.Hom.app (A.one.ker ^ n).unitToDualModules U.1
      (1 : Γ(A.carrier,U.1)) = _
    rw [(A.one.ker ^ n).unitToDualModules_app_one_dualFrame ξ hξ, hinc]
  let E0 := originalAffineFrameCokernelSectionsEquiv (A.unitToIdentityDivisor n) U η hη
  let E1 := Scheme.Modules.unitMapPrincipalPartsEquiv
    (A.unitToIdentityDivisor n) η hη (τ ^ n) hcan
  let E := E0.trans E1
  refine ⟨ξ,hξ,hinc,η,hη,Scheme.Modules.dualFrame_eval_frame ξ hξ,hcan,E,?_⟩
  intro a
  have ha : a = (show Γ(A.carrier,U.1) from Scheme.Modules.localHomEval a ξ) • η :=
    Scheme.Modules.dualSection_eq_eval_smul_dualFrame a ξ hξ
  calc
    E (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1 a) =
        E (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1
          ((show Γ(A.carrier,U.1) from Scheme.Modules.localHomEval a ξ) • η)) :=
      congrArg (fun z => E
        (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1 z)) ha
    _ = _ := by
      change E1 (E0 _) = _
      exact (congrArg E1
        (originalAffineFrameCokernelSectionsEquiv_projection
          (A.unitToIdentityDivisor n) U η hη
          ((show Γ(A.carrier,U.1) from Scheme.Modules.localHomEval a ξ) • η))).trans
        (Scheme.Modules.unitMapPrincipalPartsEquiv_mk_smul
          (A.unitToIdentityDivisor n) η hη (τ ^ n) hcan
          (Scheme.Modules.localHomEval a ξ))

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_paired_local_readback
