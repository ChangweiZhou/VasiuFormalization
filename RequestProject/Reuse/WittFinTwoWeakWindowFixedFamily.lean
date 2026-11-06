import RequestProject.Reuse.WittFinTwoWeakWindowRangeRoundTripInverse
import RequestProject.Reuse.BreuilConjugatedWindowMorphismLift
import RequestProject.Reuse.BreuilFixedComparisonLiftCoherence

/-! UNCOMPILED actual full-S fixed-family reconstruction, morphism lift and coherence.
All object choices precede every morphism; no supplied comparison family. -/
noncomputable section
namespace VasiuICM
universe uK uJ uP

theorem wittFinTwoWeakWindows_exists_fixedFamily :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    let I : Ideal S := Ideal.span {E}
    ∀ (J : Type uJ) (P : J → Type uP)
      [∀ i, AddCommGroup (P i)] [∀ i, Module S (P i)]
      [∀ i, Module.Finite S (P i)] [∀ i, Module.Projective S (P i)]
      (Q : ∀ i, Submodule S (P i)) (hIP : ∀ i, I • (⊤ : Submodule S (P i)) ≤ Q i),
    letI : ∀ i, Module (S ⧸ I) (P i ⧸ Q i) := fun i => originalSubmoduleQuotientModule S (P i) I (Q i) (hIP i)
    ∀ (hproj : ∀ i, Module.Projective (S ⧸ I) (P i ⧸ Q i))
      (D : ∀ i, Q i →ₛₗ[σ] P i) (F : ∀ i, P i →ₛₗ[σ] P i),
    (∀ i (a : I) (v : P i) (q : Q i), (q : P i) = (a : S) • v →
      D i q = wittFinTwoDividedFrobenius p k a • F i v) →
    (∀ i, Submodule.span S (Set.range (D i)) = ⊤) →
    ∃ r s : J → ℕ,
    ∃ e : ∀ i, ((Fin (r i) → S) × (Fin (s i) → S)) ≃ₗ[S] P i,
    ∃ hc : ∀ i, (Q i).comap (e i).toLinearMap = LinearMap.range (idealNormalInclusion S I (Fin (r i)) (Fin (s i))),
    ∃ O : ∀ i, PrincipalNormalOperators S (Fin (r i) → S) (Fin (s i) → S) E σ,
      (∀ i v, e i ((O i).frobenius v) = F i (e i v)) ∧
      (∀ i q, e i ((O i).divided q) =
        D i (normalCoordinateSubmoduleEquiv S (P i) I (Fin (r i)) (Fin (s i)) (Q i) (e i) (hc i)
          (principalIdealNormalHodgeEquiv S (Fin (r i)) (Fin (s i)) E q))) ∧
      (
       let V := fun i => (Fin (r i) → S) × (Fin (s i) → S);
       let T := fun i => ringHomTensorCarrier S S σ (V i);
       letI : ∀ i, AddCommGroup (T i) := fun i => ringHomTensorAddCommGroup S S σ (V i);
       letI : ∀ i, Module S (T i) := fun i => ringHomTensorTargetModule S S σ (V i);
       let Ulin := fun i => principalNormalRepresentationLinearEquiv S (Fin (r i) → S) (Fin (s i) → S) E σ
         (wittPrincipalNormal_regular p k (Fin (s i) → S)) (O i)
         ((Pi.basisFun S (Fin (r i))).prod (Pi.basisFun S (Fin (s i))));
       let j := fun i => principalNormalMap S (Fin (r i) → S) (Fin (s i) → S) E;
       let c := fun i => LinearMap.prodMap
         (E • (LinearMap.id : (Fin (r i) → S) →ₗ[S] (Fin (r i) → S)))
         (LinearMap.id : (Fin (s i) → S) →ₗ[S] (Fin (s i) → S));
       let φ := fun i => (Ulin i).symm.toLinearMap.comp (j i);
       let ψ := fun i => (c i).comp (Ulin i).toLinearMap;
       let B := fun i => (Ulin i).trans (e i);
       ∃ H : ∀ i, LinearMap.range (φ i) ≃ₗ[S] Q i,
       ∃ Drev : ∀ i, LinearMap.range (φ i) →ₛₗ[σ] T i,
       ∃ Frev : ∀ i, T i →ₛₗ[σ] T i,
         (∀ i,
           (φ i).comp (ψ i) = E • (LinearMap.id : T i →ₗ[S] T i) ∧
           (∀ q, (H i q : P i) = B i (q : T i)) ∧
           (∀ v, Drev i ((φ i).rangeRestrict v) = ringHomTensorTmul S S σ (V i) 1 v) ∧
           (∀ z, Frev i z = ringHomTensorTmul S S σ (V i) 1 (ψ i z)) ∧
           (∀ q, B i (Drev i q) = D i (H i q)) ∧
           (∀ z, B i (Frev i z) = F i (B i z)) ∧
           (∀ q : Q i, ((H i).symm q : T i) = (B i).symm (q : P i)) ∧
           (∀ y : P i, (B i).symm (F i y) = Frev i ((B i).symm y)) ∧
           (∀ q : Q i, (B i).symm (D i q) = Drev i ((H i).symm q))) ∧
         (∀ (i j : J) (g : P i →ₗ[S] P j) (gQ : Q i →ₗ[S] Q j),
           (∀ q : Q i, (gQ q : P j) = g (q : P i)) →
           (∀ q : Q i, g (D i q) = D j (gQ q)) →
           let g0 := ((B j).symm.toLinearMap.comp g).comp (B i).toLinearMap;
           ∃! f : V i →ₗ[S] V j,
             ringHomTensorMap S S σ (V i) (V j) f = g0 ∧
             (∀ v, ringHomTensorMap S S σ (V i) (V j) f (φ i v) = φ j (f v)) ∧
             (∀ z, B j (ringHomTensorMap S S σ (V i) (V j) f z) = g (B i z)) ∧
             (∀ hf : ∀ v, ringHomTensorMap S S σ (V i) (V j) f (φ i v) = φ j (f v),
               ∀ q, H j (breuilRangeRestriction S σ (V i) (V j) (φ i) (φ j) f hf q) = gQ (H i q))) ∧
       ((∀ (i j : J) (g : P i →ₗ[S] P j) (f1 f2 : V i →ₗ[S] V j),
        (∀ v, ringHomTensorMap S S σ (V i) (V j) f1 (φ i v) = φ j (f1 v)) →
        (∀ v, ringHomTensorMap S S σ (V i) (V j) f2 (φ i v) = φ j (f2 v)) →
        (∀ z, B j (ringHomTensorMap S S σ (V i) (V j) f1 z) = g (B i z)) →
        (∀ z, B j (ringHomTensorMap S S σ (V i) (V j) f2 z) = g (B i z)) → f1 = f2) ∧
      (∀ (i : J) (f : V i →ₗ[S] V i),
        (∀ v, ringHomTensorMap S S σ (V i) (V i) f (φ i v) = φ i (f v)) →
        (∀ z, B i (ringHomTensorMap S S σ (V i) (V i) f z) = B i z) →
        f = LinearMap.id) ∧
      (∀ (i j l : J) (g12 : P i →ₗ[S] P j) (g23 : P j →ₗ[S] P l)
        (f12 : V i →ₗ[S] V j) (f23 : V j →ₗ[S] V l)
        (hf12 : ∀ v, ringHomTensorMap S S σ (V i) (V j) f12 (φ i v) = φ j (f12 v))
        (hf23 : ∀ v, ringHomTensorMap S S σ (V j) (V l) f23 (φ j v) = φ l (f23 v)),
        (∀ z, B j (ringHomTensorMap S S σ (V i) (V j) f12 z) = g12 (B i z)) →
        (∀ z, B l (ringHomTensorMap S S σ (V j) (V l) f23 z) = g23 (B j z)) →
        ∃ hfcomp : ∀ v, ringHomTensorMap S S σ (V i) (V l) (f23.comp f12) (φ i v) = φ l ((f23.comp f12) v),
          (∀ z, B l (ringHomTensorMap S S σ (V i) (V l) (f23.comp f12) z) = (g23.comp g12) (B i z)) ∧
          breuilRangeRestriction S σ (V i) (V l) (φ i) (φ l) (f23.comp f12) hfcomp =
            (breuilRangeRestriction S σ (V j) (V l) (φ j) (φ l) f23 hf23).comp
              (breuilRangeRestriction S σ (V i) (V j) (φ i) (φ j) f12 hf12) ∧
          (∀ f13 : V i →ₗ[S] V l,
            (∀ v, ringHomTensorMap S S σ (V i) (V l) f13 (φ i v) = φ l (f13 v)) →
            (∀ z, B l (ringHomTensorMap S S σ (V i) (V l) f13 z) = (g23.comp g12) (B i z)) →
            f13 = f23.comp f12)))) := by
  classical
  intro p _ k _ _ _ S E σ I J P _ _ _ _ Q hIP
  letI : ∀ i, Module (S ⧸ I) (P i ⧸ Q i) := fun i => originalSubmoduleQuotientModule S (P i) I (Q i) (hIP i)
  intro hproj D F hact hspan
  have hobj := fun i => wittFinTwoWeakWindow_exists_rangeRoundTripInverse
    p k (P i) (Q i) (hIP i) (hproj i) (D i) (F i) (hact i) (hspan i)
  choose r s e hc O hOF hOD hround using hobj
  refine ⟨r, s, e, hc, O, hOF, hOD, ?_⟩
  let V := fun i => (Fin (r i) → S) × (Fin (s i) → S)
  let T := fun i => ringHomTensorCarrier S S σ (V i)
  letI : ∀ i, AddCommGroup (T i) := fun i => ringHomTensorAddCommGroup S S σ (V i)
  letI : ∀ i, Module S (T i) := fun i => ringHomTensorTargetModule S S σ (V i)
  let Ulin := fun i => principalNormalRepresentationLinearEquiv S (Fin (r i) → S) (Fin (s i) → S) E σ
    (wittPrincipalNormal_regular p k (Fin (s i) → S)) (O i)
    ((Pi.basisFun S (Fin (r i))).prod (Pi.basisFun S (Fin (s i))))
  let j := fun i => principalNormalMap S (Fin (r i) → S) (Fin (s i) → S) E
  let c := fun i => LinearMap.prodMap
    (E • (LinearMap.id : (Fin (r i) → S) →ₗ[S] (Fin (r i) → S)))
    (LinearMap.id : (Fin (s i) → S) →ₗ[S] (Fin (s i) → S))
  let φ := fun i => (Ulin i).symm.toLinearMap.comp (j i)
  let ψ := fun i => (c i).comp (Ulin i).toLinearMap
  let B := fun i => (Ulin i).trans (e i)
  choose H Drev Frev hp hcoe hDread hFread hDsq hFsq hicoe hiF hiD using hround
  have hinj (i : J) : Function.Injective (φ i) :=
    (Ulin i).symm.injective.comp (principalNormalMap_injective S (Fin (r i) → S) (Fin (s i) → S) E
      (wittPrincipalNormal_regular p k (Fin (s i) → S)))
  refine ⟨H, Drev, Frev, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hp i, hcoe i, hDread i, hFread i, hDsq i, hFsq i, hicoe i, hiF i, hiD i⟩
  · intro i j
    exact breuilWindowComparison_existsUnique_originalMorphism S σ (V i) (V j) (P i) (P j)
      (φ i) (φ j) (Drev i) (Drev j) (Q i) (Q j) (D i) (D j) (B i) (B j) (H i) (H j)
      (hcoe i) (hcoe j) (hDsq i) (hDsq j) (hinj j) (hDread i) (hDread j)
  · exact breuilFixedComparison_lift_coherence S σ J V P φ B hinj

end VasiuICM
#print axioms VasiuICM.wittFinTwoWeakWindows_exists_fixedFamily
