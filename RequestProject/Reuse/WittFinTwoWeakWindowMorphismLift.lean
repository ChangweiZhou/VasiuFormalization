import RequestProject.Reuse.WittFinTwoWeakWindowRangeRoundTripInverse
import RequestProject.Reuse.BreuilConjugatedWindowMorphismLift

/-! UNCOMPILED actual full-S two-window morphism lift, with reconstructions fixed before morphisms.
No supplied coordinates, comparison squares, tensor form, or injectivity premise. -/
noncomputable section
namespace VasiuICM
universe uK uP1 uP2

theorem wittFinTwoWeakWindows_exists_morphismLift :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    let I : Ideal S := Ideal.span {E}
    ∀ (P1 : Type uP1) [AddCommGroup P1] [Module S P1] [Module.Finite S P1] [Module.Projective S P1]
      (Q1 : Submodule S P1) (hIP1 : I • (⊤ : Submodule S P1) ≤ Q1),
    letI := originalSubmoduleQuotientModule S P1 I Q1 hIP1
    ∀ (hproj1 : Module.Projective (S ⧸ I) (P1 ⧸ Q1))
      (D1 : Q1 →ₛₗ[σ] P1) (F1 : P1 →ₛₗ[σ] P1),
    (∀ (a : I) (v : P1) (q : Q1), (q : P1) = (a : S) • v →
      D1 q = wittFinTwoDividedFrobenius p k a • F1 v) →
    Submodule.span S (Set.range D1) = ⊤ →
    ∀ (P2 : Type uP2) [AddCommGroup P2] [Module S P2] [Module.Finite S P2] [Module.Projective S P2]
      (Q2 : Submodule S P2) (hIP2 : I • (⊤ : Submodule S P2) ≤ Q2),
    letI := originalSubmoduleQuotientModule S P2 I Q2 hIP2
    ∀ (hproj2 : Module.Projective (S ⧸ I) (P2 ⧸ Q2))
      (D2 : Q2 →ₛₗ[σ] P2) (F2 : P2 →ₛₗ[σ] P2),
    (∀ (a : I) (v : P2) (q : Q2), (q : P2) = (a : S) • v →
      D2 q = wittFinTwoDividedFrobenius p k a • F2 v) →
    Submodule.span S (Set.range D2) = ⊤ →
    ∃ r1 s1 : ℕ,
    ∃ e1 : ((Fin r1 → S) × (Fin s1 → S)) ≃ₗ[S] P1,
    ∃ hc1 : Q1.comap e1.toLinearMap = LinearMap.range (idealNormalInclusion S I (Fin r1) (Fin s1)),
    ∃ O1 : PrincipalNormalOperators S (Fin r1 → S) (Fin s1 → S) E σ,
    ∃ r2 s2 : ℕ,
    ∃ e2 : ((Fin r2 → S) × (Fin s2 → S)) ≃ₗ[S] P2,
    ∃ hc2 : Q2.comap e2.toLinearMap = LinearMap.range (idealNormalInclusion S I (Fin r2) (Fin s2)),
    ∃ O2 : PrincipalNormalOperators S (Fin r2 → S) (Fin s2 → S) E σ,
      (∀ v, e1 (O1.frobenius v) = F1 (e1 v)) ∧
      (∀ q, e1 (O1.divided q) =
        D1 (normalCoordinateSubmoduleEquiv S P1 I (Fin r1) (Fin s1) Q1 e1 hc1
          (principalIdealNormalHodgeEquiv S (Fin r1) (Fin s1) E q))) ∧
      (∀ v, e2 (O2.frobenius v) = F2 (e2 v)) ∧
      (∀ q, e2 (O2.divided q) =
        D2 (normalCoordinateSubmoduleEquiv S P2 I (Fin r2) (Fin s2) Q2 e2 hc2
          (principalIdealNormalHodgeEquiv S (Fin r2) (Fin s2) E q))) ∧
      (let V1 := (Fin r1 → S) × (Fin s1 → S);
       letI := ringHomTensorAddCommGroup S S σ V1;
       letI := ringHomTensorTargetModule S S σ V1;
       let Ulin1 := principalNormalRepresentationLinearEquiv S (Fin r1 → S) (Fin s1 → S) E σ
         (wittPrincipalNormal_regular p k (Fin s1 → S)) O1
         ((Pi.basisFun S (Fin r1)).prod (Pi.basisFun S (Fin s1)));
       let j1 := principalNormalMap S (Fin r1 → S) (Fin s1 → S) E;
       let c1 : V1 →ₗ[S] V1 := LinearMap.prodMap
         (E • (LinearMap.id : (Fin r1 → S) →ₗ[S] (Fin r1 → S)))
         (LinearMap.id : (Fin s1 → S) →ₗ[S] (Fin s1 → S));
       let φ1 := Ulin1.symm.toLinearMap.comp j1;
       let ψ1 := c1.comp Ulin1.toLinearMap;
       let B1 := Ulin1.trans e1;
       let V2 := (Fin r2 → S) × (Fin s2 → S);
       letI := ringHomTensorAddCommGroup S S σ V2;
       letI := ringHomTensorTargetModule S S σ V2;
       let Ulin2 := principalNormalRepresentationLinearEquiv S (Fin r2 → S) (Fin s2 → S) E σ
         (wittPrincipalNormal_regular p k (Fin s2 → S)) O2
         ((Pi.basisFun S (Fin r2)).prod (Pi.basisFun S (Fin s2)));
       let j2 := principalNormalMap S (Fin r2 → S) (Fin s2 → S) E;
       let c2 : V2 →ₗ[S] V2 := LinearMap.prodMap
         (E • (LinearMap.id : (Fin r2 → S) →ₗ[S] (Fin r2 → S)))
         (LinearMap.id : (Fin s2 → S) →ₗ[S] (Fin s2 → S));
       let φ2 := Ulin2.symm.toLinearMap.comp j2;
       let ψ2 := c2.comp Ulin2.toLinearMap;
       let B2 := Ulin2.trans e2;
       ∃ H1 : LinearMap.range φ1 ≃ₗ[S] Q1,
       ∃ Drev1 : LinearMap.range φ1 →ₛₗ[σ] ringHomTensorCarrier S S σ V1,
       ∃ Frev1 : ringHomTensorCarrier S S σ V1 →ₛₗ[σ] ringHomTensorCarrier S S σ V1,
       ∃ H2 : LinearMap.range φ2 ≃ₗ[S] Q2,
       ∃ Drev2 : LinearMap.range φ2 →ₛₗ[σ] ringHomTensorCarrier S S σ V2,
       ∃ Frev2 : ringHomTensorCarrier S S σ V2 →ₛₗ[σ] ringHomTensorCarrier S S σ V2,
      (         φ1.comp ψ1 = E • (LinearMap.id : ringHomTensorCarrier S S σ V1 →ₗ[S] ringHomTensorCarrier S S σ V1) ∧
         (∀ q, (H1 q : P1) = B1 (q : ringHomTensorCarrier S S σ V1)) ∧
         (∀ v, Drev1 (φ1.rangeRestrict v) = ringHomTensorTmul S S σ V1 1 v) ∧
         (∀ z, Frev1 z = ringHomTensorTmul S S σ V1 1 (ψ1 z)) ∧
         (∀ q, B1 (Drev1 q) = D1 (H1 q)) ∧
         (∀ z, B1 (Frev1 z) = F1 (B1 z)) ∧
         (∀ q : Q1, (H1.symm q : ringHomTensorCarrier S S σ V1) = B1.symm (q : P1)) ∧
         (∀ y : P1, B1.symm (F1 y) = Frev1 (B1.symm y)) ∧
         (∀ q : Q1, B1.symm (D1 q) = Drev1 (H1.symm q))) ∧
      (         φ2.comp ψ2 = E • (LinearMap.id : ringHomTensorCarrier S S σ V2 →ₗ[S] ringHomTensorCarrier S S σ V2) ∧
         (∀ q, (H2 q : P2) = B2 (q : ringHomTensorCarrier S S σ V2)) ∧
         (∀ v, Drev2 (φ2.rangeRestrict v) = ringHomTensorTmul S S σ V2 1 v) ∧
         (∀ z, Frev2 z = ringHomTensorTmul S S σ V2 1 (ψ2 z)) ∧
         (∀ q, B2 (Drev2 q) = D2 (H2 q)) ∧
         (∀ z, B2 (Frev2 z) = F2 (B2 z)) ∧
         (∀ q : Q2, (H2.symm q : ringHomTensorCarrier S S σ V2) = B2.symm (q : P2)) ∧
         (∀ y : P2, B2.symm (F2 y) = Frev2 (B2.symm y)) ∧
         (∀ q : Q2, B2.symm (D2 q) = Drev2 (H2.symm q))) ∧
      (∀ (g : P1 →ₗ[S] P2) (gQ : Q1 →ₗ[S] Q2),
        (∀ q : Q1, (gQ q : P2) = g (q : P1)) →
        (∀ q : Q1, g (D1 q) = D2 (gQ q)) →
        let g0 := (B2.symm.toLinearMap.comp g).comp B1.toLinearMap;
        ∃! f : V1 →ₗ[S] V2,
          ringHomTensorMap S S σ V1 V2 f = g0 ∧
          (∀ v, ringHomTensorMap S S σ V1 V2 f (φ1 v) = φ2 (f v)) ∧
          (∀ z, B2 (ringHomTensorMap S S σ V1 V2 f z) = g (B1 z)) ∧
          (∀ hf : ∀ v, ringHomTensorMap S S σ V1 V2 f (φ1 v) = φ2 (f v),
            ∀ q, H2 (breuilRangeRestriction S σ V1 V2 φ1 φ2 f hf q) = gQ (H1 q)))) := by
  intro p _ k _ _ _ S E σ I P1 _ _ _ _ Q1 hIP1
  letI := originalSubmoduleQuotientModule S P1 I Q1 hIP1
  intro hproj1 D1 F1 hact1 hspan1 P2 _ _ _ _ Q2 hIP2
  letI := originalSubmoduleQuotientModule S P2 I Q2 hIP2
  intro hproj2 D2 F2 hact2 hspan2
  obtain ⟨r1, s1, e1, hc1, O1, hOF1, hOD1, hround1⟩ :=
    wittFinTwoWeakWindow_exists_rangeRoundTripInverse p k P1 Q1 hIP1 hproj1 D1 F1 hact1 hspan1
  obtain ⟨r2, s2, e2, hc2, O2, hOF2, hOD2, hround2⟩ :=
    wittFinTwoWeakWindow_exists_rangeRoundTripInverse p k P2 Q2 hIP2 hproj2 D2 F2 hact2 hspan2
  refine ⟨r1, s1, e1, hc1, O1, r2, s2, e2, hc2, O2, hOF1, hOD1, hOF2, hOD2, ?_⟩
  let V1 := (Fin r1 → S) × (Fin s1 → S)
  letI := ringHomTensorAddCommGroup S S σ V1
  letI := ringHomTensorTargetModule S S σ V1
  let Ulin1 := principalNormalRepresentationLinearEquiv S (Fin r1 → S) (Fin s1 → S) E σ
    (wittPrincipalNormal_regular p k (Fin s1 → S)) O1
    ((Pi.basisFun S (Fin r1)).prod (Pi.basisFun S (Fin s1)))
  let j1 := principalNormalMap S (Fin r1 → S) (Fin s1 → S) E
  let c1 : V1 →ₗ[S] V1 := LinearMap.prodMap
    (E • (LinearMap.id : (Fin r1 → S) →ₗ[S] (Fin r1 → S)))
    (LinearMap.id : (Fin s1 → S) →ₗ[S] (Fin s1 → S))
  let φ1 := Ulin1.symm.toLinearMap.comp j1
  let ψ1 := c1.comp Ulin1.toLinearMap
  let B1 := Ulin1.trans e1
  let V2 := (Fin r2 → S) × (Fin s2 → S)
  letI := ringHomTensorAddCommGroup S S σ V2
  letI := ringHomTensorTargetModule S S σ V2
  let Ulin2 := principalNormalRepresentationLinearEquiv S (Fin r2 → S) (Fin s2 → S) E σ
    (wittPrincipalNormal_regular p k (Fin s2 → S)) O2
    ((Pi.basisFun S (Fin r2)).prod (Pi.basisFun S (Fin s2)))
  let j2 := principalNormalMap S (Fin r2 → S) (Fin s2 → S) E
  let c2 : V2 →ₗ[S] V2 := LinearMap.prodMap
    (E • (LinearMap.id : (Fin r2 → S) →ₗ[S] (Fin r2 → S)))
    (LinearMap.id : (Fin s2 → S) →ₗ[S] (Fin s2 → S))
  let φ2 := Ulin2.symm.toLinearMap.comp j2
  let ψ2 := c2.comp Ulin2.toLinearMap
  let B2 := Ulin2.trans e2
  obtain ⟨H1, Drev1, Frev1, hp1, hcoe1, hDread1, hFread1, hDsq1, hFsq1, hicoe1, hiF1, hiD1⟩ := hround1
  obtain ⟨H2, Drev2, Frev2, hp2, hcoe2, hDread2, hFread2, hDsq2, hFsq2, hicoe2, hiF2, hiD2⟩ := hround2
  refine ⟨H1, Drev1, Frev1, H2, Drev2, Frev2,
    ⟨hp1, hcoe1, hDread1, hFread1, hDsq1, hFsq1, hicoe1, hiF1, hiD1⟩,
    ⟨hp2, hcoe2, hDread2, hFread2, hDsq2, hFsq2, hicoe2, hiF2, hiD2⟩, ?_⟩
  have hinj2 : Function.Injective φ2 :=
    Ulin2.symm.injective.comp (principalNormalMap_injective S (Fin r2 → S) (Fin s2 → S) E
      (wittPrincipalNormal_regular p k (Fin s2 → S)))
  exact breuilWindowComparison_existsUnique_originalMorphism S σ V1 V2 P1 P2
    φ1 φ2 Drev1 Drev2 Q1 Q2 D1 D2 B1 B2 H1 H2
    hcoe1 hcoe2 hDsq1 hDsq2 hinj2 hDread1 hDread2

end VasiuICM
#print axioms VasiuICM.wittFinTwoWeakWindows_exists_morphismLift
