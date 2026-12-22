import RequestProject.Vasiu.TensorLiftCoefficientSurjective

noncomputable section
universe u v w z t
open scoped TensorProduct
namespace VasiuICM
variable {K : Type u} {S : Type v} {B : Type w} {C : Type z} {T : Type t}
  [CommRing K] [CommRing S] [CommRing B] [CommRing C] [CommRing T]
  [Algebra K S] [Algebra K B] [Algebra K C] [Algebra K T]

/-- Scalar extension of a surjective diagonal lift gives a surjective diagonal
lift of the scalar-extended legs. The actual tensor generators provide preimages. -/
theorem tensorLift_of_leftCoefficient_surjective
    (l : B →ₐ[K] T) (r : C →ₐ[K] T)
    (h : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id S S)
      (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)))) :
    Function.Surjective (Algebra.TensorProduct.lift
      (Algebra.TensorProduct.map (AlgHom.id S S) l)
      (Algebra.TensorProduct.map (AlgHom.id S S) r) (fun _ _ => Commute.all _ _)) := by
  let θ := Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)
  let f := Algebra.TensorProduct.map (AlgHom.id S S) θ
  let g := Algebra.TensorProduct.lift
    (Algebra.TensorProduct.map (AlgHom.id S S) l)
    (Algebra.TensorProduct.map (AlgHom.id S S) r) (fun _ _ => Commute.all _ _)
  have hm (z : S ⊗[K] (B ⊗[K] C)) : f z ∈ g.range := by
    induction z using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using! g.range.zero_mem
    | add x y hx hy => simpa only [map_add] using! g.range.add_mem hx hy
    | tmul s p =>
      induction p using TensorProduct.induction_on with
      | zero => simpa only [TensorProduct.tmul_zero,map_zero] using! g.range.zero_mem
      | add x y hx hy =>
        simpa only [TensorProduct.tmul_add,map_add] using! g.range.add_mem hx hy
      | tmul b c =>
        refine ⟨(s ⊗ₜ[K] b) ⊗ₜ[S] ((1:S) ⊗ₜ[K] c),?_⟩
        change g ((s ⊗ₜ[K] b) ⊗ₜ[S] ((1:S) ⊗ₜ[K] c)) = f (s ⊗ₜ[K] (b ⊗ₜ[K] c))
        simp only [g,f,θ,Algebra.TensorProduct.lift_tmul,
          Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul,mul_one]
  intro t
  obtain ⟨z,hz⟩ := h t
  rw [← hz]
  exact hm z

end VasiuICM
#print axioms VasiuICM.tensorLift_of_leftCoefficient_surjective
