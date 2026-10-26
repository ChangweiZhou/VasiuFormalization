import Mathlib.RingTheory.DedekindDomain.Different

/-! Native different membership is the multiplier condition on the genuine
ordinary-trace integral lattice. No principal-different equality is assumed. -/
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

 theorem mem_different_iff_traceIntegral_multiplier (y : B) :
    y ∈ differentIdeal P B ↔
      ∀ x : F, (∀ c : B, Algebra.trace E F (x * algebraMap B F c) ∈
        (algebraMap P E).range) →
        algebraMap B F y * x ∈ (algebraMap B F).range := by
  have hcoe : y ∈ differentIdeal P B ↔
      algebraMap B F y ∈ (↑(differentIdeal P B) : FractionalIdeal B⁰ F) := by
    constructor
    · exact FractionalIdeal.mem_coeIdeal_of_mem B⁰
    · intro hy
      obtain ⟨z,hz,hzy⟩ := (FractionalIdeal.mem_coeIdeal B⁰).mp hy
      exact (IsFractionRing.injective B F hzy) ▸ hz
  have hdual : ∀ x : F,
      x ∈ FractionalIdeal.dual P E (1 : FractionalIdeal B⁰ F) ↔
      ∀ c : B, Algebra.trace E F (x * algebraMap B F c) ∈
        (algebraMap P E).range := by
    intro x
    letI : NeZero (1 : FractionalIdeal B⁰ F) := ⟨one_ne_zero⟩
    rw [FractionalIdeal.mem_dual one_ne_zero]
    constructor
    · intro hx c
      exact hx _ (FractionalIdeal.coe_mem_one B⁰ c)
    · intro hx c hc
      obtain ⟨b,rfl⟩ := (FractionalIdeal.mem_one_iff B⁰).mp hc
      exact hx b
  letI : NeZero (1 : FractionalIdeal B⁰ F) := ⟨one_ne_zero⟩
  rw [hcoe, coeIdeal_differentIdeal P E F B,
    FractionalIdeal.mem_inv_iff (FractionalIdeal.dual_ne_zero P E one_ne_zero)]
  constructor
  · intro hy x hx
    exact (FractionalIdeal.mem_one_iff B⁰).mp (hy x ((hdual x).mpr hx))
  · intro hy x hx
    exact (FractionalIdeal.mem_one_iff B⁰).mpr (hy x ((hdual x).mp hx))

end VasiuICM
#print axioms VasiuICM.mem_different_iff_traceIntegral_multiplier
