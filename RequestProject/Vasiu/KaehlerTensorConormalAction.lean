import Mathlib.RingTheory.Kaehler.Basic

/-! The native conormal quotient, with its literal tensor action factored through
multiplication. No smoothness, regularity, or domain assumption is used. -/
noncomputable section
open scoped TensorProduct
namespace VasiuICM
variable (K B : Type*) [CommRing K] [CommRing B] [Algebra K B]

theorem kaehler_tensor_smul_eq_mu_smul (c : B ⊗[K] B) (w : Ω[B⁄K]) :
    c • w = (Algebra.TensorProduct.lmul' K c) • w := by
  have hc : c - algebraMap B (B ⊗[K] B)
      (Algebra.TensorProduct.lmul' K c) ∈ KaehlerDifferential.ideal K B := by
    simp [RingHom.mem_ker]
  have hz := Ideal.Cotangent.smul_eq_zero_of_mem hc w
  rw [sub_smul, algebraMap_smul] at hz
  exact sub_eq_zero.mp hz

theorem kaehler_fromIdeal_surjective :
    Function.Surjective (KaehlerDifferential.fromIdeal K B) :=
  (KaehlerDifferential.ideal K B).toCotangent_surjective

theorem kaehler_fromIdeal_difference (b : B) :
    KaehlerDifferential.fromIdeal K B
      ⟨1 ⊗ₜ[K] b - b ⊗ₜ[K] 1,
        KaehlerDifferential.one_smul_sub_smul_one_mem_ideal K b⟩ =
      KaehlerDifferential.D K B b := rfl

end VasiuICM
#print axioms VasiuICM.kaehler_tensor_smul_eq_mu_smul
#print axioms VasiuICM.kaehler_fromIdeal_surjective
#print axioms VasiuICM.kaehler_fromIdeal_difference

