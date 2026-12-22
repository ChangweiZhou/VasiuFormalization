import RequestProject.Vasiu.CoinducedFieldTraceRealization

/-! Every B-linear functional on the actual coinduced dual acts in the genuine
fraction field by multiplication by its value on trace. Denominators are
cleared inside the original B, not in an assumed finite branch algebra. -/
noncomputable section
universe u v w z t
open scoped nonZeroDivisors
namespace VasiuICM
variable (P : Type u) [CommRing P] [IsDomain P]
  (B : Type v) [CommRing B] [IsDomain B] [Algebra P B]
  [Module.Finite P B] [Module.IsTorsionFree P B]
  (E : Type w) [Field E] [Algebra P E] [IsFractionRing P E]
  (F : Type z) [Field F] [Algebra B F] [IsFractionRing B F]
  [Algebra P F] [IsScalarTower P B F]
  [Algebra E F] [IsScalarTower P E F]
  [Module.Finite E F] [Algebra.IsSeparable E F]
  {ι : Type t} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι P B)

 theorem coinducedHom_trace_evaluation_field
    (psi : CoHom P B P →ₗ[B] B) (ell : CoHom P B P) :
    algebraMap B F (psi ell) =
      algebraMap B F (psi (CoHom.of (Algebra.trace P B))) *
        coinducedTraceRealization P B E F b ell := by
  let R := coinducedTraceRealization P B E F b
  let tau : CoHom P B P := CoHom.of (Algebra.trace P B)
  obtain ⟨c,d,hd,hfrac⟩ := IsFractionRing.div_surjective (A:=B) (R ell)
  have hd0 : algebraMap B F d ≠ 0 := by
    simpa only [map_zero] using!
      (IsFractionRing.injective B F).ne (nonZeroDivisors.ne_zero hd)
  have hc : algebraMap B F d * R ell = algebraMap B F c := by
    rw [← hfrac]
    exact mul_div_cancel₀ _ hd0
  have hell : d • ell = c • tau := by
    apply coinducedTraceElement_injective P B E F b
    change R (d • ell) = R (c • tau)
    rw [map_smul,map_smul]
    rw [Algebra.smul_def, Algebra.smul_def]
    rw [coinducedTraceRealization_trace, mul_one]
    exact hc
  have hp := congrArg (fun phi : CoHom P B P => algebraMap B F (psi phi)) hell
  change algebraMap B F (psi (d • ell)) = algebraMap B F (psi (c • tau)) at hp
  simp only [map_smul, smul_eq_mul, map_mul] at hp
  apply mul_left_cancel₀ hd0
  calc
    algebraMap B F d * algebraMap B F (psi ell) =
        algebraMap B F c * algebraMap B F (psi tau) := hp
    _ = algebraMap B F d * (algebraMap B F (psi tau) * R ell) := by
      rw [← hc]
      ring

end VasiuICM
#print axioms VasiuICM.coinducedHom_trace_evaluation_field
