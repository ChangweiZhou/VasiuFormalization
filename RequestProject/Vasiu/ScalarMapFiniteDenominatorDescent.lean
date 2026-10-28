import RequestProject.Vasiu.CoefficientStageAmbientSquare
import RequestProject.Vasiu.FiniteTensorElementDescent

/-! Lift actual finite denominators while extending the SAME scalar-linear
map; both denominator and image readbacks are retained at one stage. -/
noncomputable section
universe u v w z t
open scoped TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} {B : Type w} {C : Type z}
  [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]

private theorem denominator_tensor_map_apply
    (D : Subalgebra R S) (z : D ⊗[R] B) :
    tensorCoefficientMap D z = LinearMap.rTensor B D.val.toLinearMap z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul d b => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

 theorem scalarMap_finite_denominators_descend
    {ι : Type t} [Fintype ι] (D : Subalgebra R S) (hD : D.FG)
    (f : D ⊗[R] B →ₐ[D] D ⊗[R] C)
    (g : S ⊗[R] B →ₐ[S] S ⊗[R] C)
    (hfg : (tensorCoefficientMap D).comp (f.restrictScalars R) =
      (g.restrictScalars R).comp (tensorCoefficientMap D))
    (x : ι → S ⊗[R] B) :
    ∃ (E : Subalgebra R S) (hDE : D ≤ E), E.FG ∧
      ∃ y : ι → E ⊗[R] B,
        (∀ i, tensorCoefficientMap E (y i) = x i) ∧
        ∀ i, tensorCoefficientMap E
          (coefficientStageScalarMapExtension hDE f (y i)) = g (x i) := by
  classical
  obtain ⟨E,hDE,hE,hy⟩ := finite_tensor_elements_descend Finset.univ D hD x
  choose y hy using (fun i => hy i (Finset.mem_univ i))
  have hread (i : ι) : tensorCoefficientMap E (y i) = x i := by
    rw [denominator_tensor_map_apply]
    exact hy i
  refine ⟨E,hDE,hE,y,hread,?_⟩
  intro i
  have hpoint := DFunLike.congr_fun
    (coefficientStageScalarMapExtension_ambient_square hDE f g hfg) (y i)
  change tensorCoefficientMap E
    (coefficientStageScalarMapExtension hDE f (y i)) = g (tensorCoefficientMap E (y i)) at hpoint
  exact hpoint.trans (congrArg g (hread i))

end VasiuICM
#print axioms VasiuICM.scalarMap_finite_denominators_descend
