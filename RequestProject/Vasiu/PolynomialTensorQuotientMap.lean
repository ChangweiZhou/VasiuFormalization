import RequestProject.Vasiu.PolynomialRelativeTensorQuotient

/-! The actual polynomial-relative tensor quotient map, including its kernel
and the literal multiplication square. No quotient comparison is an input. -/
noncomputable section
open scoped TensorProduct
namespace VasiuICM
variable (K B : Type*) [CommRing K] [CommRing B]
  [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]

theorem exists_polynomial_tensor_quotient_map :
    let b := algebraMap (Polynomial K) B Polynomial.X
    let r : B ⊗[K] B := 1 ⊗ₜ[K] b - b ⊗ₜ[K] 1
    ∃ f : (B ⊗[K] B) →+* (B ⊗[Polynomial K] B),
      Function.Surjective f ∧ RingHom.ker f = Ideal.span {r} ∧
      (Algebra.TensorProduct.lmul' (Polynomial K)).toRingHom.comp f =
        (Algebra.TensorProduct.lmul' K).toRingHom ∧
      ∀ a c : B, f (a ⊗ₜ[K] c) = a ⊗ₜ[Polynomial K] c := by
  let b := algebraMap (Polynomial K) B Polynomial.X
  let r : B ⊗[K] B := 1 ⊗ₜ[K] b - b ⊗ₜ[K] 1
  obtain ⟨E,hE⟩ := polynomial_relativeTensor_quotient K B
  let f : (B ⊗[K] B) →+* (B ⊗[Polynomial K] B) :=
    E.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {r}))
  have hf : Function.Surjective f :=
    E.surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f = Ideal.span {r} := by
    ext z
    change E (Ideal.Quotient.mk (Ideal.span {r}) z) = 0 ↔ z ∈ Ideal.span {r}
    rw [← E.map_zero, E.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have htmul : ∀ a c : B, f (a ⊗ₜ[K] c) = a ⊗ₜ[Polynomial K] c := hE
  have hμ : (Algebra.TensorProduct.lmul' (Polynomial K)).toRingHom.comp f =
      (Algebra.TensorProduct.lmul' K).toRingHom := by
    apply RingHom.ext
    intro z
    change Algebra.TensorProduct.lmul' (Polynomial K) (f z) =
      Algebra.TensorProduct.lmul' K z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
        rw [htmul]
        simp only [Algebra.TensorProduct.lmul'_apply_tmul]
    | add x y hx hy =>
        simp only [map_add,hx,hy]
  exact ⟨f,hf,hker,hμ,htmul⟩

end VasiuICM
#print axioms VasiuICM.exists_polynomial_tensor_quotient_map

