import RequestProject.Vasiu.FinitePresentationMapCoefficientDescent

/-! Actual scalar-linear tensor-stage maps, with their literal comparison
square to the supplied map after extension to the full coefficient ring. -/
noncomputable section
universe u v w
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} {B : Type w}
  [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B]

theorem finite_presentation_scalar_map_descends
    (n m : ℕ) (p : Fin m → MvPolynomial (Fin n) R)
    (A : Subalgebra R S) (hA : A.FG)
    (f : S ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)) →ₐ[S] S ⊗[R] B) :
    ∃ (D : Subalgebra R S), A ≤ D ∧ D.FG ∧
      ∃ f₀ : D ⊗[R] (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)) →ₐ[D] D ⊗[R] B,
        (tensorCoefficientMap D).comp (f₀.restrictScalars R) =
          (f.restrictScalars R).comp (tensorCoefficientMap D) := by
  let C := MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)
  let g : C →ₐ[R] S ⊗[R] B :=
    (f.restrictScalars R).comp Algebra.TensorProduct.includeRight
  obtain ⟨D,hAD,hD,g₀,hg₀⟩ := finite_presentation_map_coefficients_descend n m p A hA g
  let f₀ : D ⊗[R] C →ₐ[D] D ⊗[R] B :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft g₀
      (fun _ _ => Commute.all _ _)
  refine ⟨D,hAD,hD,f₀,?_⟩
  apply Algebra.TensorProduct.ext'
  intro d c
  have hgc : tensorCoefficientMap D (g₀ c) = f (1 ⊗ₜ[R] c) := by
    exact DFunLike.congr_fun hg₀ c
  have hfc : f ((d : S) ⊗ₜ[R] c) = ((d : S) ⊗ₜ[R] (1 : B)) * f (1 ⊗ₜ[R] c) := by
    calc
      f ((d : S) ⊗ₜ[R] c) =
          f ((algebraMap S (S ⊗[R] C) (d : S)) * (1 ⊗ₜ[R] c)) := by
        congr 1
        try simp [Algebra.TensorProduct.algebraMap_apply]
        all_goals
          dsimp only [C]
          rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = ((d : S) ⊗ₜ[R] (1 : B)) * f (1 ⊗ₜ[R] c) := by
        rw [map_mul, f.commutes]
        rfl
  change tensorCoefficientMap D (f₀ (d ⊗ₜ[R] c)) = f ((d : S) ⊗ₜ[R] c)
  rw [hfc]
  change tensorCoefficientMap D ((d ⊗ₜ[R] (1 : B)) * g₀ c) = _
  rw [map_mul,hgc]
  rfl

end VasiuICM
#print axioms VasiuICM.finite_presentation_scalar_map_descends
