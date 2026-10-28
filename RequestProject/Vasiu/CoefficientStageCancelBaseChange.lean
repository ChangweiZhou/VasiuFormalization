import RequestProject.Vasiu.FinitePresentationMapCoefficientDescent

/-! Canonical tensor cancellation intertwines the SAME descended scalar map
with its supplied actual ambient map. -/
noncomputable section
universe u v w z
open TensorProduct
namespace VasiuICM
variable {R0 : Type u} {R : Type v} {B : Type w} {C : Type z}
  [CommRing R0] [CommRing R] [Algebra R0 R]
  [CommRing B] [Algebra R0 B] [CommRing C] [Algebra R0 C]

theorem coefficientStage_cancelBaseChange_one_tmul
    (E : Subalgebra R0 R) (y : E ⊗[R0] B) :
    Algebra.TensorProduct.cancelBaseChange R0 E R R B (1 ⊗ₜ[E] y) =
      tensorCoefficientMap E y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [tmul_zero, map_zero]
  | tmul e b =>
    rw [Algebra.TensorProduct.cancelBaseChange_tmul]
    change (((e : R) * 1) ⊗ₜ[R0] b) = (e : R) ⊗ₜ[R0] b
    rw [mul_one]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

theorem coefficientStage_cancelBaseChange_tmul
    (E : Subalgebra R0 R) (r : R) (y : E ⊗[R0] B) :
    Algebra.TensorProduct.cancelBaseChange R0 E R R B (r ⊗ₜ[E] y) =
      r • tensorCoefficientMap E y := by
  have h := (Algebra.TensorProduct.cancelBaseChange R0 E R R B).toLinearMap.map_smul r
    (1 ⊗ₜ[E] y)
  change (Algebra.TensorProduct.cancelBaseChange R0 E R R B) (r • (1 ⊗ₜ[E] y)) =
    r • (Algebra.TensorProduct.cancelBaseChange R0 E R R B) (1 ⊗ₜ[E] y) at h
  simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    coefficientStage_cancelBaseChange_one_tmul] using h

theorem coefficientStage_cancelBaseChange_intertwines
    (E : Subalgebra R0 R)
    (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C)
    (g : R ⊗[R0] B →ₐ[R] R ⊗[R0] C)
    (h : ∀ y, tensorCoefficientMap E (f y) = g (tensorCoefficientMap E y)) :
    (Algebra.TensorProduct.cancelBaseChange R0 E R R C).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id R R) f) =
      g.comp (Algebra.TensorProduct.cancelBaseChange R0 E R R B).toAlgHom := by
  apply Algebra.TensorProduct.ext'
  intro r y
  change Algebra.TensorProduct.cancelBaseChange R0 E R R C (r ⊗ₜ[E] f y) =
    g (Algebra.TensorProduct.cancelBaseChange R0 E R R B (r ⊗ₜ[E] y))
  rw [coefficientStage_cancelBaseChange_tmul, coefficientStage_cancelBaseChange_tmul,
    map_smul, h]

end VasiuICM
#print axioms VasiuICM.coefficientStage_cancelBaseChange_one_tmul
#print axioms VasiuICM.coefficientStage_cancelBaseChange_tmul
#print axioms VasiuICM.coefficientStage_cancelBaseChange_intertwines
