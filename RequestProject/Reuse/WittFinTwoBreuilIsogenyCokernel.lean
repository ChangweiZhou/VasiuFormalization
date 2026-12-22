import Mathlib.RingTheory.Flat.TorsionFree
import RequestProject.Reuse.WittFinTwoBreuilReversePair
import RequestProject.Reuse.BreuilMorphismCokernelOperators
import RequestProject.Reuse.AwayLocalizedSurjectionCokernelTorsion
import RequestProject.Reuse.AwayLocalizedInjectivityDescent

/-! The actual cokernel of a full-S Breuil-window p-isogeny has descended operators,
p-power torsion and the literal length-one finite-free resolution supplied by its source maps.
No categorical projective-dimension or group-classification assertion. -/
noncomputable section
namespace VasiuICM
universe uK uQ0 uQ1 uI0 uI1

theorem wittFinTwoBreuilIsogeny_exists_cokernelOperators :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    let σ : S →+* S := wittPowerSeriesFrobenius 2 p k
    ∀ (Q0 : Type uQ0) (Q1 : Type uQ1)
      [AddCommGroup Q0] [Module S Q0] [AddCommGroup Q1] [Module S Q1]
      (ι0 : Type uI0) (ι1 : Type uI1) [Finite ι0] [Finite ι1]
      (b0 : Module.Basis ι0 S Q0) (b1 : Module.Basis ι1 S Q1),
    let T0 := ringHomTensorCarrier S S σ Q0
    let T1 := ringHomTensorCarrier S S σ Q1
    letI := ringHomTensorAddCommGroup S S σ Q0
    letI := ringHomTensorAddCommGroup S S σ Q1
    letI := ringHomTensorTargetModule S S σ Q0
    letI := ringHomTensorTargetModule S S σ Q1
    ∀ (φ0 : Q0 →ₗ[S] T0) (φ1 : Q1 →ₗ[S] T1) (g : Q0 →ₗ[S] Q1),
    (∀ z : T0 ⧸ LinearMap.range φ0, E • z = 0) →
    (∀ z : T1 ⧸ LinearMap.range φ1, E • z = 0) →
    let gσ := ringHomTensorMap S S σ Q0 Q1 g
    (∀ q, gσ (φ0 q) = φ1 (g q)) →
    Function.Bijective (IsLocalizedModule.map (Submonoid.powers (p : S))
      (LocalizedModule.mkLinearMap (Submonoid.powers (p : S)) Q0)
      (LocalizedModule.mkLinearMap (Submonoid.powers (p : S)) Q1) g) →
    let M := Q1 ⧸ LinearMap.range g
    let N := T1 ⧸ LinearMap.range gσ
    letI := ringHomTensorAddCommGroup S S σ M
    letI := ringHomTensorTargetModule S S σ M
    Function.Injective g ∧
    Function.Exact g (LinearMap.range g).mkQ ∧
    Function.Surjective (LinearMap.range g).mkQ ∧
    Module.Finite S M ∧
    ∃ n : ℕ, Module.IsTorsionBy S M ((p : S) ^ n) ∧
    ∃ (ψ0 : T0 →ₗ[S] Q0) (ψ1 : T1 →ₗ[S] Q1),
      Function.Injective φ0 ∧ Function.Injective φ1 ∧
      φ0.comp ψ0 = E • (LinearMap.id : T0 →ₗ[S] T0) ∧
      ψ0.comp φ0 = E • (LinearMap.id : Q0 →ₗ[S] Q0) ∧
      φ1.comp ψ1 = E • (LinearMap.id : T1 →ₗ[S] T1) ∧
      ψ1.comp φ1 = E • (LinearMap.id : Q1 →ₗ[S] Q1) ∧
      (∀ z, g (ψ0 z) = ψ1 (gσ z)) ∧
      ∃ C : N ≃ₗ[S] ringHomTensorCarrier S S σ M,
      ∃ Φ : M →ₗ[S] ringHomTensorCarrier S S σ M,
      ∃ Ψ : ringHomTensorCarrier S S σ M →ₗ[S] M,
        (∀ z : T1, C (Submodule.Quotient.mk z) =
          ringHomTensorMap S S σ Q1 M (LinearMap.range g).mkQ z) ∧
        (∀ (a : S) (q : Q1),
          C (Submodule.Quotient.mk (ringHomTensorTmul S S σ Q1 a q)) =
            ringHomTensorTmul S S σ M a (Submodule.Quotient.mk q)) ∧
        (∀ q : Q1, Φ (Submodule.Quotient.mk q) = C (Submodule.Quotient.mk (φ1 q))) ∧
        (∀ z : T1, Ψ (C (Submodule.Quotient.mk z)) = Submodule.Quotient.mk (ψ1 z)) ∧
        Φ.comp Ψ = E • (LinearMap.id : ringHomTensorCarrier S S σ M →ₗ[S] ringHomTensorCarrier S S σ M) ∧
        Ψ.comp Φ = E • (LinearMap.id : M →ₗ[S] M) := by
  intro p _ k _ _ _ S E σ Q0 Q1 _ _ _ _ ι0 ι1 _ _ b0 b1 T0 T1
  letI := ringHomTensorAddCommGroup S S σ Q0
  letI := ringHomTensorAddCommGroup S S σ Q1
  letI := ringHomTensorTargetModule S S σ Q0
  letI := ringHomTensorTargetModule S S σ Q1
  intro φ0 φ1 g htor0 htor1 gσ hφ hloc M N
  letI := ringHomTensorAddCommGroup S S σ M
  letI := ringHomTensorTargetModule S S σ M
  letI : IsDomain S := wittFinTwo_isDomain p k
  letI : Module.Free S Q0 := Module.Free.of_basis b0
  letI : Module.Finite S Q0 := Module.Finite.of_basis b0
  letI : Module.Free S Q1 := Module.Free.of_basis b1
  letI : Module.Finite S Q1 := Module.Finite.of_basis b1
  have hpS : (p : S) ≠ 0 := by
    intro h
    have h0 := congrArg (MvPowerSeries.constantCoeff : S →+* WittVector p k) h
    exact (WittVector.irreducible (k := k) p).ne_zero
      (by simpa only [map_natCast, map_zero] using! h0)
  have hregular : IsSMulRegular Q0 (p : S) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero hpS)
  have hinjg : Function.Injective g :=
    awayLocalizedMap_injective_of_source_regular S Q0 Q1 (p : S) g hregular hloc.1
  obtain ⟨n, hptor⟩ := awayLocalizedSurjection_exists_cokernelPowerTorsion S Q0 Q1 (p : S) g hloc.2
  obtain ⟨hinj0, ψ0, ⟨hp0, hl0⟩, hu0⟩ :=
    wittFinTwoBreuilCokernel_existsUnique_reversePair p k Q0 ι0 b0 φ0 htor0
  obtain ⟨hinj1, ψ1, ⟨hp1, hl1⟩, hu1⟩ :=
    wittFinTwoBreuilCokernel_existsUnique_reversePair p k Q1 ι1 b1 φ1 htor1
  obtain ⟨hψ, C, Φ, Ψ, hC, hCpure, hΦ, hΨ, hp, hl⟩ :=
    breuilMorphism_exists_cokernelOperators S σ E Q0 Q1 φ0 ψ0 φ1 ψ1 g
      (fun z => LinearMap.congr_fun hp0 z) (fun z => LinearMap.congr_fun hp1 z) hinj1 hφ
  exact ⟨hinjg, LinearMap.exact_map_mkQ_range g, (LinearMap.range g).mkQ_surjective,
    inferInstance, n, hptor, ψ0, ψ1, hinj0, hinj1, hp0, hl0, hp1, hl1,
    hψ, C, Φ, Ψ, hC, hCpure, hΦ, hΨ, hp, hl⟩

end VasiuICM
#print axioms VasiuICM.wittFinTwoBreuilIsogeny_exists_cokernelOperators
