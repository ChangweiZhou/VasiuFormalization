import RequestProject.Vasiu.TensorMapSurjectiveOfGeneratorPreimages
import RequestProject.Vasiu.FiniteTensorRingElementDescent
import RequestProject.Vasiu.FiniteTensorEqualityDescent

/-! Surjectivity of the SAME fixed map descends from finitely many actual
preimages of target generators. Only the target must be finite type. -/
noncomputable section
universe u v w z
open scoped TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} {B : Type w} {C : Type z}
  [CommRing R] [CommRing S] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra R B] [Algebra R C]

private theorem tensor_left_map_rTensor
    {D E : Type*} [CommRing D] [CommRing E] [Algebra R D] [Algebra R E]
    (a : D →ₐ[R] E) (z : D ⊗[R] C) :
    Algebra.TensorProduct.map a (AlgHom.id R C) z = LinearMap.rTensor C a.toLinearMap z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul d c => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

 theorem fixed_tensor_map_coefficient_square
    {D E : Type*} [CommRing D] [CommRing E] [Algebra R D] [Algebra R E]
    (a : D →ₐ[R] E) (f : B →ₐ[R] C) (z : D ⊗[R] B) :
    Algebra.TensorProduct.map a (AlgHom.id R C)
        (Algebra.TensorProduct.map (AlgHom.id D D) f z) =
      Algebra.TensorProduct.map (AlgHom.id E E) f
        (Algebra.TensorProduct.map a (AlgHom.id R B) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul d b => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

 theorem polynomial_target_map_eventually_surjective
    (f : B →ₐ[R] C) (n : ℕ) (q : MvPolynomial (Fin n) R →ₐ[R] C)
    (hq : Function.Surjective q) (A : Subalgebra R S) (hA : A.FG)
    (hf : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id S S) f)) :
    ∃ E : Subalgebra R S, A ≤ E ∧ E.FG ∧
      Function.Surjective (Algebra.TensorProduct.map (AlgHom.id E E) f) := by
  classical
  choose x hx using fun i : Fin n => hf ((1 : S) ⊗ₜ[R] q (MvPolynomial.X i))
  obtain ⟨D,hAD,hD,y,hy⟩ := finite_tensor_ring_elements_descend A hA x
  let z (i : Fin n) : D ⊗[R] C := Algebra.TensorProduct.map (AlgHom.id D D) f (y i)
  let w (i : Fin n) : D ⊗[R] C := (1 : D) ⊗ₜ[R] q (MvPolynomial.X i)
  have heq (i : Fin n) : LinearMap.rTensor C D.val.toLinearMap (z i) =
      LinearMap.rTensor C D.val.toLinearMap (w i) := by
    rw [← tensor_left_map_rTensor,← tensor_left_map_rTensor]
    change tensorCoefficientMap D (z i) = tensorCoefficientMap D (w i)
    have hh := fixed_tensor_map_coefficient_square D.val f (y i)
    change tensorCoefficientMap D (z i) =
      Algebra.TensorProduct.map (AlgHom.id S S) f (tensorCoefficientMap D (y i)) at hh
    rw [hh,hy i,hx i]
    simp only [w,tensorCoefficientMap,Algebra.TensorProduct.map_tmul,map_one,AlgHom.id_apply]
  obtain ⟨E,hDE,hE,hkill⟩ := finite_tensor_equalities_descend Finset.univ D hD z w
    (fun i _ => heq i)
  refine ⟨E,hAD.trans hDE,hE,?_⟩
  apply scalar_tensorMap_surjective_of_generator_preimages n q hq
    (Algebra.TensorProduct.map (AlgHom.id E E) f)
    (fun i => coefficientStageMap hDE (y i))
  intro i
  have hh := hkill i (Finset.mem_univ i)
  rw [← tensor_left_map_rTensor,← tensor_left_map_rTensor] at hh
  change coefficientStageMap hDE (z i) = coefficientStageMap hDE (w i) at hh
  have hnat := fixed_tensor_map_coefficient_square (Subalgebra.inclusion hDE) f (y i)
  change coefficientStageMap hDE (z i) =
    Algebra.TensorProduct.map (AlgHom.id E E) f (coefficientStageMap hDE (y i)) at hnat
  rw [hnat] at hh
  simpa only [w,coefficientStageMap,Algebra.TensorProduct.map_tmul,map_one,AlgHom.id_apply] using! hh

 theorem finite_type_map_eventually_surjective
    [Algebra.FiniteType R C] (f : B →ₐ[R] C) (A : Subalgebra R S) (hA : A.FG)
    (hf : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id S S) f)) :
    ∃ E : Subalgebra R S, A ≤ E ∧ E.FG ∧
      Function.Surjective (Algebra.TensorProduct.map (AlgHom.id E E) f) := by
  obtain ⟨n,q,hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R C)
  exact polynomial_target_map_eventually_surjective f n q hq A hA hf

end VasiuICM
#print axioms VasiuICM.fixed_tensor_map_coefficient_square
#print axioms VasiuICM.polynomial_target_map_eventually_surjective
#print axioms VasiuICM.finite_type_map_eventually_surjective
