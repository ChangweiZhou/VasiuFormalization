import RequestProject.Vasiu.CoinducedFieldTraceRealization

/-! A whole-lattice functional whose h-multiple is ordinary trace has the
forced field representative 1/h. No B-action on the scalar target is used. -/
noncomputable section
universe u v w z t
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

include b in
 theorem traceFunctional_fieldFormula_of_multiple
    (ell : B →ₗ[P] P) (h : B) (hn : h ≠ 0)
    (hm : ∀ c : B, ell (h*c) = Algebra.trace P B c) (a c : B) :
    algebraMap P E (ell (a*c)) =
      Algebra.trace E F ((algebraMap B F a / algebraMap B F h) * algebraMap B F c) := by
  let R := coinducedTraceRealization P B E F b
  have he : h • CoHom.of ell = CoHom.of (Algebra.trace P B) := by
    apply CoHom.ext
    intro c
    exact hm c
  have hx : algebraMap B F h * R (CoHom.of ell) = 1 := by
    have hh := congrArg R he
    rw [map_smul] at hh
    rw [Algebra.smul_def] at hh
    exact hh.trans (coinducedTraceRealization_trace P B E F b)
  have hh : algebraMap B F h ≠ 0 := by
    simpa only [map_zero] using! (IsFractionRing.injective B F).ne hn
  have hi : R (CoHom.of ell) = 1 / algebraMap B F h := by
    apply (eq_div_iff hh).mpr
    simpa only [mul_comm] using! hx
  have hs := coinducedTraceElement_spec P B E F b (CoHom.of ell) (a*c)
  change Algebra.trace E F (R (CoHom.of ell) * algebraMap B F (a*c)) =
    algebraMap P E (ell (a*c)) at hs
  rw [hi, (algebraMap B F).map_mul] at hs
  exact hs.symm.trans (congrArg (Algebra.trace E F) (by ring))

end VasiuICM
#print axioms VasiuICM.traceFunctional_fieldFormula_of_multiple
