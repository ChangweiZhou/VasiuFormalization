import RequestProject.Reuse.WittFinTwoPrincipalWindowRoundTrip
import RequestProject.Reuse.WeakOriginalNormalOperators
import RequestProject.Reuse.PrincipalIdealNormalOperatorAdapter

/-! UNCOMPILED full-S original weak-window reconstruction without supplied coordinates. -/
noncomputable section
namespace VasiuICM
universe uK uP

theorem wittFinTwoWeakWindow_exists_rangeRoundTrip :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    let I : Ideal S := Ideal.span {E}
    ∀ (P : Type uP) [AddCommGroup P] [Module S P] [Module.Finite S P] [Module.Projective S P]
      (Q : Submodule S P) (hIP : I • (⊤ : Submodule S P) ≤ Q),
    letI := originalSubmoduleQuotientModule S P I Q hIP
    ∀ (hproj : Module.Projective (S ⧸ I) (P ⧸ Q))
      (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
    (∀ (a : I) (v : P) (q : Q), (q : P) = (a : S) • v →
      D q = wittFinTwoDividedFrobenius p k a • F v) →
    Submodule.span S (Set.range D) = ⊤ →
    ∃ r s : ℕ,
    ∃ e : ((Fin r → S) × (Fin s → S)) ≃ₗ[S] P,
    ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion S I (Fin r) (Fin s)),
    ∃ O : PrincipalNormalOperators S (Fin r → S) (Fin s → S) E σ,
      (∀ v, e (O.frobenius v) = F (e v)) ∧
      (∀ q, e (O.divided q) =
        D (normalCoordinateSubmoduleEquiv S P I (Fin r) (Fin s) Q e hc
          (principalIdealNormalHodgeEquiv S (Fin r) (Fin s) E q))) ∧
      (let V := (Fin r → S) × (Fin s → S);
       letI := ringHomTensorAddCommGroup S S σ V;
       letI := ringHomTensorTargetModule S S σ V;
       let Ulin := principalNormalRepresentationLinearEquiv S (Fin r → S) (Fin s → S) E σ
         (wittPrincipalNormal_regular p k (Fin s → S)) O
         ((Pi.basisFun S (Fin r)).prod (Pi.basisFun S (Fin s)));
       let j := principalNormalMap S (Fin r → S) (Fin s → S) E;
       let c : V →ₗ[S] V := LinearMap.prodMap
         (E • (LinearMap.id : (Fin r → S) →ₗ[S] (Fin r → S)))
         (LinearMap.id : (Fin s → S) →ₗ[S] (Fin s → S));
       let φ := Ulin.symm.toLinearMap.comp j;
       let ψ := c.comp Ulin.toLinearMap;
       let B := Ulin.trans e;
       ∃ H : LinearMap.range φ ≃ₗ[S] Q,
       ∃ Drev : LinearMap.range φ →ₛₗ[σ] ringHomTensorCarrier S S σ V,
       ∃ Frev : ringHomTensorCarrier S S σ V →ₛₗ[σ] ringHomTensorCarrier S S σ V,
         φ.comp ψ = E • (LinearMap.id : ringHomTensorCarrier S S σ V →ₗ[S] ringHomTensorCarrier S S σ V) ∧
         (∀ q, (H q : P) = B (q : ringHomTensorCarrier S S σ V)) ∧
         (∀ v, Drev (φ.rangeRestrict v) = ringHomTensorTmul S S σ V 1 v) ∧
         (∀ z, Frev z = ringHomTensorTmul S S σ V 1 (ψ z)) ∧
         (∀ q, B (Drev q) = D (H q)) ∧
         (∀ z, B (Frev z) = F (B z))) := by
  intro p _ k _ _ _ S E σ I P _ _ _ _ Q hIP
  letI := originalSubmoduleQuotientModule S P I Q hIP
  intro hproj D F hact hspan
  have hI : I ≤ Ring.jacobson S :=
    le_sup_left.trans (wittFinTwoRelation_prime_le_jacobson p k)
  obtain ⟨r, s, e, hc, U, hDU, hFU⟩ := weakOriginalWindow_exists_normalOperators
    S P I hI Q hIP σ (wittFinTwoDividedFrobenius p k) (σ E)
    (wittFinTwoDividedFrobenius_relation p k) (principalIdealGenerator S E)
    (wittFinTwoDividedFrobenius_generator p k) D F hact hspan hproj
  let δ := wittFinTwoDividedFrobenius p k
  let D0 := idealNormalSubmoduleDivided S I σ δ (Fin r) (Fin s) U
  let F0 := idealNormalFrobenius S σ (σ E) (Fin r) (Fin s) U
  have ha := idealNormalSubmoduleDivided_ideal_action S I σ δ (σ E) (Fin r) (Fin s)
    (wittFinTwoDividedFrobenius_relation p k) U
  have hd := idealNormalSubmoduleDivided_span S I σ δ (Fin r) (Fin s)
    (principalIdealGenerator S E) (wittFinTwoDividedFrobenius_generator p k) U
  let O := principalOperatorsOfIdealNormal S (Fin r) (Fin s) E σ δ D0 F0
    (wittFinTwoDividedFrobenius_generator p k) ha hd
  have hOF : ∀ v, e (O.frobenius v) = F (e v) := hFU
  have hOD : ∀ q, e (O.divided q) =
      D (normalCoordinateSubmoduleEquiv S P I (Fin r) (Fin s) Q e hc
        (principalIdealNormalHodgeEquiv S (Fin r) (Fin s) E q)) := by
    intro q
    exact hDU (principalIdealNormalHodgeEquiv S (Fin r) (Fin s) E q)
  refine ⟨r, s, e, hc, O, hOF, hOD, ?_⟩
  let V := (Fin r → S) × (Fin s → S)
  letI := ringHomTensorAddCommGroup S S σ V
  letI := ringHomTensorTargetModule S S σ V
  let Ulin := principalNormalRepresentationLinearEquiv S (Fin r → S) (Fin s → S) E σ
    (wittPrincipalNormal_regular p k (Fin s → S)) O
    ((Pi.basisFun S (Fin r)).prod (Pi.basisFun S (Fin s)))
  let j := principalNormalMap S (Fin r → S) (Fin s → S) E
  let c : V →ₗ[S] V := LinearMap.prodMap
    (E • (LinearMap.id : (Fin r → S) →ₗ[S] (Fin r → S)))
    (LinearMap.id : (Fin s → S) →ₗ[S] (Fin s → S))
  let φ := Ulin.symm.toLinearMap.comp j
  let ψ := c.comp Ulin.toLinearMap
  obtain ⟨h, Drev, Frev, hp, hcoe, hDread, hFread, hDsq, hFsq, hidentify⟩ :=
    wittFinTwoPrincipalWindow_exists_rangeRoundTrip p k r s O
  let hodge := principalIdealNormalHodgeEquiv S (Fin r) (Fin s) E
  let native := normalCoordinateSubmoduleEquiv S P I (Fin r) (Fin s) Q e hc
  let H : LinearMap.range φ ≃ₗ[S] Q := h.trans (hodge.trans native)
  refine ⟨H, Drev, Frev, hp, ?_, hDread, hFread, ?_, ?_⟩
  · intro q
    change e ((h q : LinearMap.range j) : V) = e (Ulin (q : ringHomTensorCarrier S S σ V))
    rw [hcoe]
  · intro q
    change e (Ulin (Drev q)) = D (native (hodge (h q)))
    rw [hDsq]
    exact hOD (h q)
  · intro z
    change e (Ulin (Frev z)) = F (e (Ulin z))
    rw [hFsq]
    exact hOF (Ulin z)

end VasiuICM
#print axioms VasiuICM.wittFinTwoWeakWindow_exists_rangeRoundTrip
