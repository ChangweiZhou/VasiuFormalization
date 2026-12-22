import Mathlib.RingTheory.DedekindDomain.Different

/-! Honest intermediate: a native principal different identifies the genuine
ordinary-trace integral lattice. The different equality is an explicit input;
no geometric producer or perfectness is claimed here. -/
noncomputable section
universe u v w z
open scoped nonZeroDivisors
namespace VasiuICM
variable (P : Type u) [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
  (B : Type v) [CommRing B] [IsDomain B] [IsDedekindDomain B]
  [Algebra P B] [Module.IsTorsionFree P B]
  (E : Type w) [Field E] [Algebra P E] [IsFractionRing P E]
  (F : Type z) [Field F] [Algebra B F] [IsFractionRing B F]
  [Algebra P F] [IsScalarTower P B F]
  [Algebra E F] [IsScalarTower P E F]
  [Module.Finite E F] [Algebra.IsSeparable E F] [IsIntegralClosure B P F]

 theorem principalDifferent_codifferent
    (h : B) (hd : differentIdeal P B = Ideal.span {h}) :
    FractionalIdeal.dual P E (1 : FractionalIdeal B⁰ F) =
      FractionalIdeal.spanSingleton B⁰ ((algebraMap B F h)⁻¹) := by
  have he := coeIdeal_differentIdeal P E F B
  rw [hd, FractionalIdeal.coeIdeal_span_singleton] at he
  have hi := congrArg (fun I : FractionalIdeal B⁰ F => I⁻¹) he
  try dsimp only at hi
  rw [FractionalIdeal.spanSingleton_inv, inv_inv] at hi
  exact hi.symm

 theorem traceIntegral_iff_scaled_element
    (h : B) (hd : differentIdeal P B = Ideal.span {h}) (x : F) :
    (∀ c : B, Algebra.trace E F (x * algebraMap B F c) ∈ (algebraMap P E).range) ↔
      ∃ a : B, algebraMap B F a / algebraMap B F h = x := by
  have hm : x ∈ FractionalIdeal.dual P E (1 : FractionalIdeal B⁰ F) ↔
      ∀ c : B, Algebra.trace E F (x * algebraMap B F c) ∈ (algebraMap P E).range := by
    letI : NeZero (1 : FractionalIdeal B⁰ F) := ⟨one_ne_zero⟩
    rw [FractionalIdeal.mem_dual one_ne_zero]
    constructor
    · intro hx c
      exact hx _ (FractionalIdeal.coe_mem_one B⁰ c)
    · intro hx c hc
      obtain ⟨b,rfl⟩ := (FractionalIdeal.mem_one_iff B⁰).mp hc
      exact hx b
  rw [← hm, principalDifferent_codifferent P B E F h hd,
    FractionalIdeal.mem_spanSingleton]
  simp only [Algebra.smul_def, div_eq_mul_inv]

 theorem scaled_trace_integral
    (h : B) (hd : differentIdeal P B = Ideal.span {h}) (a c : B) :
    Algebra.trace E F ((algebraMap B F a / algebraMap B F h) * algebraMap B F c) ∈
      (algebraMap P E).range :=
  ((traceIntegral_iff_scaled_element P B E F h hd _).mpr ⟨a,rfl⟩) c

end VasiuICM
#print axioms VasiuICM.traceIntegral_iff_scaled_element
#print axioms VasiuICM.scaled_trace_integral
