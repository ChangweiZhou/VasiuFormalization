import Mathlib.RingTheory.Trace.Basic

/-! Ordinary algebra trace on an actual rank-one selected summand. The
multiplication formula is explicit; geometric production of that formula is
separate. No reducedness or characteristic assumption. -/
noncomputable section
namespace VasiuICM
variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
    [Module.Free R B] [Module.Finite R B]

theorem algebraTrace_selected_rankOne
    (σ : B →ₐ[R] R) (e : B) (he : σ e = 1)
    (hmul : ∀ c : B, e * c = σ c • e) (b : B) :
    Algebra.trace R B (e * b) = σ b := by
  have hL : Algebra.lmul R B e = σ.toLinearMap.smulRight e := by
    ext c
    exact hmul c
  have ht : Algebra.trace R B e = 1 := by
    rw [Algebra.trace_apply, hL, LinearMap.trace_smulRight]
    exact he
  rw [hmul b, map_smul, ht, smul_eq_mul, mul_one]
end VasiuICM
#print axioms VasiuICM.algebraTrace_selected_rankOne
