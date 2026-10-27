import RequestProject.Vasiu.PolynomialTensorLocalNoether
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-! Descent of the actual local diagonal calculation to the whole
polynomial chart. Finite generation of the relative diagonal kernel is
derived from the original finite module, not supplied as a premise. -/
noncomputable section
universe u
open scoped TensorProduct
open AlgebraicGeometry
namespace VasiuICM
variable (K B : Type u) [CommRing K] [CommRing B]
  [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]

theorem polynomial_tensor_noether_eq_differential_coefficient
    [IsNoetherianRing K] [Module.Finite (Polynomial K) B]
    [SmoothOfRelativeDimension 1 (ActualTensorDiagonal.baseMorphism K B)]
    (e : Ω[B⁄K] ≃ₗ[B] B) :
    noetherDiagonalImage
      (Algebra.TensorProduct.lmul' (Polynomial K) : B ⊗[Polynomial K] B →ₐ[Polynomial K] B).toRingHom =
      Ideal.span {e (KaehlerDifferential.D K B (algebraMap (Polynomial K) B Polynomial.X))} := by
  let P := Polynomial K
  let D := B ⊗[P] B
  let μ := (Algebra.TensorProduct.lmul' P : D →ₐ[P] B).toRingHom
  letI : Module.Finite P D := inferInstance
  letI : IsNoetherianRing D := IsNoetherianRing.of_finite P D
  have hfg : (RingHom.ker μ).FG := Ideal.fg_of_isNoetherianRing _
  have hμ : Function.Surjective μ := by
    intro b
    exact ⟨b ⊗ₜ[P] 1, by simp [μ]⟩
  apply Ideal.eq_of_localization_maximal
  intro q hq
  letI : q.IsMaximal := hq
  rw [noetherDiagonalImage_localization μ hμ hfg q,
    Ideal.map_span,Set.image_singleton]
  exact polynomial_tensor_local_noether_eq K B ⟨q,inferInstance⟩ e

end VasiuICM
#print axioms VasiuICM.polynomial_tensor_noether_eq_differential_coefficient

