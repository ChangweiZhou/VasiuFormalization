import RequestProject.Reuse.WittFinTwoWeakWindowRangeRoundTripInverse
import RequestProject.Reuse.WittFinTwoBreuilCokernelResidueBasis

/-! UNCOMPILED actual produced Breuil-object certificates on the same reconstruction tuple.
Native cokernel and the exact produced ht.module are retained, with scalar readback. -/
noncomputable section
namespace VasiuICM
universe uK uP

theorem wittFinTwoWeakWindow_exists_breuilObjectRoundTrip :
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
         (∀ z, B (Frev z) = F (B z)) ∧
         (∀ q : Q, (H.symm q : ringHomTensorCarrier S S σ V) = B.symm (q : P)) ∧
         (∀ y : P, B.symm (F y) = Frev (B.symm y)) ∧
         (∀ q : Q, B.symm (D q) = Drev (H.symm q)) ∧
         Function.Injective φ ∧
         ∃ ht : Module.IsTorsionBy S (ringHomTensorCarrier S S σ V ⧸ LinearMap.range φ) E,
           letI := ht.module;
           ∃ n : ℕ,
             Nonempty (Module.Basis (Fin n) (S ⧸ Ideal.span {E})
               (ringHomTensorCarrier S S σ V ⧸ LinearMap.range φ)) ∧
             Module.Finite (S ⧸ Ideal.span {E})
               (ringHomTensorCarrier S S σ V ⧸ LinearMap.range φ) ∧
             Module.Free (S ⧸ Ideal.span {E})
               (ringHomTensorCarrier S S σ V ⧸ LinearMap.range φ) ∧
             (∀ (a : S) (z : ringHomTensorCarrier S S σ V ⧸ LinearMap.range φ),
               Ideal.Quotient.mk (Ideal.span {E}) a • z = a • z)) := by
  intro p _ k _ _ _ S E σ I P _ _ _ _ Q hIP
  letI := originalSubmoduleQuotientModule S P I Q hIP
  intro hproj D F hact hspan
  obtain ⟨r, s, e, hc, O, hOF, hOD, hround⟩ :=
    wittFinTwoWeakWindow_exists_rangeRoundTripInverse p k P Q hIP hproj D F hact hspan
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
  obtain ⟨H, Drev, Frev, hp, hcoe, hDread, hFread, hDsq, hFsq, hicoe, hiF, hiD⟩ := hround
  have hinj : Function.Injective φ :=
    Ulin.symm.injective.comp (principalNormalMap_injective S (Fin r → S) (Fin s → S) E
      (wittPrincipalNormal_regular p k (Fin s → S)))
  have ht : Module.IsTorsionBy S (ringHomTensorCarrier S S σ V ⧸ LinearMap.range φ) E := by
    apply (Module.isTorsionBy_quotient_iff (LinearMap.range φ) E).mpr
    intro z
    exact ⟨ψ z, LinearMap.congr_fun hp z⟩
  refine ⟨H, Drev, Frev, hp, hcoe, hDread, hFread, hDsq, hFsq, hicoe, hiF, hiD, hinj, ht, ?_⟩
  letI := ht.module
  obtain ⟨n, hb, hfinite, hfree⟩ := wittFinTwoBreuilCokernel_exists_nativeResidueBasis
    p k V (Fin r ⊕ Fin s) ((Pi.basisFun S (Fin r)).prod (Pi.basisFun S (Fin s))) φ ht
  refine ⟨n, hb, hfinite, hfree, ?_⟩
  intro a z
  rfl

end VasiuICM
#print axioms VasiuICM.wittFinTwoWeakWindow_exists_breuilObjectRoundTrip
