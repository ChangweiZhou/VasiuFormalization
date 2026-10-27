import RequestProject.Vasiu.NativeDifferentTraceMultiplier
import RequestProject.Vasiu.CoinducedHomTraceEvaluationField
import RequestProject.Vasiu.NoetherAnnihilatorTraceEvaluation
import RequestProject.Vasiu.LocalizedNoetherImage

/-! The actual Noether diagonal image equals the native different. This uses
whole-lattice trace representatives and denominator cancellation, not a
principal different, assumed trace perfectness, or a finite local branch. -/
noncomputable section
universe u v w z t
open scoped nonZeroDivisors
open TensorProduct
namespace VasiuICM
variable (P : Type u) [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
  (B : Type v) [CommRing B] [IsDomain B] [IsDedekindDomain B]
  [Algebra P B] [Module.Finite P B] [Module.IsTorsionFree P B]
  (E : Type w) [Field E] [Algebra P E] [IsFractionRing P E]
  (F : Type z) [Field F] [Algebra B F] [IsFractionRing B F]
  [Algebra P F] [IsScalarTower P B F]
  [Algebra E F] [IsScalarTower P E F]
  [Module.Finite E F] [Algebra.IsSeparable E F] [IsIntegralClosure B P F]
  {ι : Type t} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι P B)

include E F b in
 theorem mem_different_iff_coinduced_trace_evaluation (y : B) :
    y ∈ differentIdeal P B ↔
      ∃ psi : CoHom P B P →ₗ[B] B,
        psi (CoHom.of (Algebra.trace P B)) = y := by
  rw [mem_different_iff_traceIntegral_multiplier P B E F]
  constructor
  · intro hy
    let R := coinducedTraceRealization P B E F b
    let L : CoHom P B P →ₗ[B] F :=
      (LinearMap.mulLeft B (algebraMap B F y)).comp R
    let e := LinearEquiv.ofInjective (Algebra.linearMap B F)
      (IsFractionRing.injective B F)
    have hL : ∀ ell, L ell ∈ LinearMap.range (Algebra.linearMap B F) := by
      intro ell
      exact hy (R ell) (coinducedTraceRealization_integral P B E F b ell)
    let psi : CoHom P B P →ₗ[B] B :=
      e.symm.toLinearMap.comp (L.codRestrict _ hL)
    have hpsi : ∀ ell, algebraMap B F (psi ell) =
        algebraMap B F y * R ell := by
      intro ell
      exact congrArg Subtype.val (e.apply_symm_apply ⟨L ell,hL ell⟩)
    refine ⟨psi,?_⟩
    apply IsFractionRing.injective B F
    rw [hpsi]
    change algebraMap B F y * coinducedTraceRealization P B E F b
      (CoHom.of (Algebra.trace P B)) = algebraMap B F y
    rw [coinducedTraceRealization_trace,mul_one]
  · rintro ⟨psi,hpsi⟩ x hx
    obtain ⟨ell,hell⟩ := exists_coinducedTraceRealization_of_integral P B E F b x hx
    refine ⟨psi ell,?_⟩
    rw [coinducedHom_trace_evaluation_field P B E F b psi ell,hpsi,hell]

include E F b in
 theorem noetherDiagonalImage_eq_nativeDifferent :
    noetherDiagonalImage
      (Algebra.TensorProduct.lmul' P : B ⊗[P] B →ₐ[P] B).toRingHom =
      differentIdeal P B := by
  let mu : B ⊗[P] B →+* B :=
    (Algebra.TensorProduct.lmul' P : B ⊗[P] B →ₐ[P] B).toRingHom
  have hmu : Function.Surjective mu := by
    intro a
    refine ⟨a ⊗ₜ[P] 1,?_⟩
    change a * 1 = a
    exact mul_one a
  ext y
  change y ∈ (KaehlerDifferential.ideal P B).annihilator.map mu ↔ _
  rw [Ideal.mem_map_iff_of_surjective mu hmu,
    mem_different_iff_coinduced_trace_evaluation P B E F b]
  constructor
  · rintro ⟨z,hz,hzy⟩
    refine ⟨diagonalAnnihilatorCoinducedHom b z hz,?_⟩
    exact (diagonal_annihilator_mul_eq_trace_evaluation b z hz).symm.trans hzy
  · rintro ⟨psi,hpsi⟩
    obtain ⟨z,hz,_,htrace⟩ := coinducedHom_exists_diagonal_annihilator b psi
    exact ⟨z,hz,htrace.trans hpsi⟩

end VasiuICM
#print axioms VasiuICM.mem_different_iff_coinduced_trace_evaluation
#print axioms VasiuICM.noetherDiagonalImage_eq_nativeDifferent
