import RequestProject.Vasiu.FinitePresentationMapCoefficientDescent

/-! Equality of actual maps from a finite-generator quotient is witnessed
after ONE finite coefficient enlargement. Relations need not be finitely
presented for this equality step. -/
noncomputable section
universe u v w
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} {B : Type w}
  [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B]

/-- The equality required for an actual diagram/cocycle descends by checking
its finite source-generator images. No equality at a finite stage is assumed. -/
theorem finite_type_map_equality_coefficients_descend
    (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R))
    (A : Subalgebra R S) (hA : A.FG)
    (g h : (MvPolynomial (Fin n) R ⧸ I) →ₐ[R] A ⊗[R] B)
    (heq : (tensorCoefficientMap A).comp g = (tensorCoefficientMap A).comp h) :
    ∃ (D : Subalgebra R S) (hAD : A ≤ D), D.FG ∧
      (Algebra.TensorProduct.map (Subalgebra.inclusion hAD) (AlgHom.id R B)).comp g =
      (Algebra.TensorProduct.map (Subalgebra.inclusion hAD) (AlgHom.id R B)).comp h := by
  classical
  let q := Ideal.Quotient.mkₐ R I
  have hv (z : A ⊗[R] B) : tensorCoefficientMap A z =
      LinearMap.rTensor B A.val.toLinearMap z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add z z' hz hz' => simp only [map_add, hz, hz']
  have hx (i : Fin n) :
      LinearMap.rTensor B A.val.toLinearMap (g (q (MvPolynomial.X i))) =
      LinearMap.rTensor B A.val.toLinearMap (h (q (MvPolynomial.X i))) := by
    rw [← hv, ← hv]
    exact DFunLike.congr_fun heq (q (MvPolynomial.X i))
  obtain ⟨D,hAD,hD,hkill⟩ := finite_tensor_equalities_descend
    Finset.univ A hA (fun i : Fin n => g (q (MvPolynomial.X i)))
      (fun i : Fin n => h (q (MvPolynomial.X i))) (fun i _ => hx i)
  refine ⟨D,hAD,hD,?_⟩
  let v : A ⊗[R] B →ₐ[R] D ⊗[R] B :=
    Algebra.TensorProduct.map (Subalgebra.inclusion hAD) (AlgHom.id R B)
  have hv' (z : A ⊗[R] B) : v z =
      LinearMap.rTensor B (Subalgebra.inclusion hAD).toLinearMap z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add z z' hz hz' => simp only [map_add, hz, hz']
  apply Ideal.Quotient.algHom_ext
  ext i
  change v (g (q (MvPolynomial.X i))) = v (h (q (MvPolynomial.X i)))
  rw [hv',hv']
  exact hkill i (Finset.mem_univ i)

end VasiuICM
#print axioms VasiuICM.finite_type_map_equality_coefficients_descend
