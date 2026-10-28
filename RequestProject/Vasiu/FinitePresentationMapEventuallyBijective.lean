import Mathlib.RingTheory.FinitePresentation
import RequestProject.Vasiu.PolynomialModelMapEventuallyBijective

/-! Eventual bijectivity of the SAME canonical scalar extension of a fixed
map between arbitrary finitely presented algebra models. -/
noncomputable section
universe u v w z
open TensorProduct
namespace VasiuICM

private theorem polynomial_presentation_for_map_bijectivity
    (R : Type u) [CommRing R] (B : Type w) [CommRing B] [Algebra R B]
    [Algebra.FinitePresentation R B] :
    ∃ (n m : ℕ) (p : Fin m → MvPolynomial (Fin n) R),
      Nonempty ((MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range p)) ≃ₐ[R] B) := by
  obtain ⟨n,I,e,hI⟩ := (Algebra.FinitePresentation.iff (R := R) (A := B)).mp inferInstance
  obtain ⟨m,p,hp⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  refine ⟨n,m,p,?_⟩
  change Ideal.span (Set.range p) = I at hp
  rw [hp]
  exact ⟨e⟩

variable {R : Type u} {S : Type v} {B : Type w} {C : Type z}
  [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B] [Algebra.FinitePresentation R B]
  [CommRing C] [Algebra R C] [Algebra.FinitePresentation R C]

theorem finite_presentation_map_eventually_bijective
    (f : B →ₐ[R] C) (A : Subalgebra R S) (hA : A.FG)
    (hf : Function.Bijective (Algebra.TensorProduct.map (AlgHom.id S S) f)) :
    ∃ D : Subalgebra R S, A ≤ D ∧ D.FG ∧
      Function.Bijective (Algebra.TensorProduct.map (AlgHom.id D D) f) := by
  obtain ⟨n,r,p,⟨ep⟩⟩ := polynomial_presentation_for_map_bijectivity R B
  obtain ⟨m,s,q,⟨eq⟩⟩ := polynomial_presentation_for_map_bijectivity R C
  let f0 := eq.symm.toAlgHom.comp (f.comp ep.toAlgHom)
  let epS := Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) ep
  let eqS := Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) eq
  have hcompS : Algebra.TensorProduct.map (AlgHom.id S S) f0 =
      eqS.symm.toAlgHom.comp ((Algebra.TensorProduct.map (AlgHom.id S S) f).comp epS.toAlgHom) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rfl
  have hf0 : Function.Bijective (Algebra.TensorProduct.map (AlgHom.id S S) f0) := by
    rw [hcompS]
    exact eqS.symm.bijective.comp (hf.comp epS.bijective)
  obtain ⟨D,hAD,hD,hfD⟩ := polynomial_model_map_eventually_bijective n m r s p q f0 A hA hf0
  let epD := Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[D] D) ep
  let eqD := Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[D] D) eq
  have hcompD : Algebra.TensorProduct.map (AlgHom.id D D) f =
      eqD.toAlgHom.comp ((Algebra.TensorProduct.map (AlgHom.id D D) f0).comp epD.symm.toAlgHom) := by
    apply Algebra.TensorProduct.ext'
    intro d b
    change d ⊗ₜ[R] f b = d ⊗ₜ[R] eq (eq.symm (f (ep (ep.symm b))))
    rw [ep.apply_symm_apply,eq.apply_symm_apply]
  refine ⟨D,hAD,hD,?_⟩
  rw [hcompD]
  exact eqD.bijective.comp (hfD.comp epD.symm.bijective)

end VasiuICM
#print axioms VasiuICM.finite_presentation_map_eventually_bijective
