import RequestProject.Vasiu.CoefficientStageScalarMapCoherence

/-! Direct extensions of the SAME maps compose along coefficient stages
and retain bijectivity when an actual inverse is present. -/
noncomputable section
universe u v w z
open TensorProduct
namespace VasiuICM
variable {R : Type u} {S : Type v} {B : Type w} {C : Type z}
  [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]

theorem coefficientStageScalarMapExtension_trans
    {A D E : Subalgebra R S} (hAD : A ≤ D) (hDE : D ≤ E)
    (f : A ⊗[R] C →ₐ[A] A ⊗[R] B) :
    coefficientStageScalarMapExtension hDE (coefficientStageScalarMapExtension hAD f) =
      coefficientStageScalarMapExtension (hAD.trans hDE) f := by
  have hm (z : A ⊗[R] B) :
      coefficientStageMap hDE (coefficientStageMap hAD z) =
        coefficientStageMap (hAD.trans hDE) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  apply Algebra.TensorProduct.ext'
  intro e c
  rw [scalarTensorMap_tmul
    (coefficientStageScalarMapExtension hDE (coefficientStageScalarMapExtension hAD f)) e c,
    scalarTensorMap_tmul (coefficientStageScalarMapExtension (hAD.trans hDE) f) e c]
  apply congrArg (fun z : E ⊗[R] B => (e ⊗ₜ[R] (1 : B)) * z)
  rw [coefficientStageScalarMapExtension_one_tmul,
    coefficientStageScalarMapExtension_one_tmul,
    coefficientStageScalarMapExtension_one_tmul]
  exact hm _

theorem coefficientStageScalarMapExtension_equiv_bijective
    {A D : Subalgebra R S} (hAD : A ≤ D)
    (e : A ⊗[R] C ≃ₐ[A] A ⊗[R] B) :
    Function.Bijective (coefficientStageScalarMapExtension hAD e.toAlgHom) := by
  let f := coefficientStageScalarMapExtension hAD e.toAlgHom
  let g := coefficientStageScalarMapExtension hAD e.symm.toAlgHom
  have hel : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id A _ := by
    apply AlgHom.ext
    intro x
    exact e.symm_apply_apply x
  have her : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id A _ := by
    apply AlgHom.ext
    intro x
    exact e.apply_symm_apply x
  have hl : g.comp f = AlgHom.id D _ := by
    dsimp only [f,g]
    rw [← coefficientStageScalarMapExtension_comp,hel,coefficientStageScalarMapExtension_id]
  have hr : f.comp g = AlgHom.id D _ := by
    dsimp only [f,g]
    rw [← coefficientStageScalarMapExtension_comp,her,coefficientStageScalarMapExtension_id]
  have hleft : Function.LeftInverse g f := fun x => DFunLike.congr_fun hl x
  have hright : Function.RightInverse g f := fun x => DFunLike.congr_fun hr x
  exact ⟨hleft.injective,hright.surjective⟩

/-- Extending a canonical tensor map is the canonical tensor map at the larger stage. -/
theorem coefficientStageScalarMapExtension_tensorMap
    {A D : Subalgebra R S} (hAD : A ≤ D) (f : C →ₐ[R] B) :
    coefficientStageScalarMapExtension hAD
      (Algebra.TensorProduct.map (AlgHom.id A A) f) =
      Algebra.TensorProduct.map (AlgHom.id D D) f := by
  apply Algebra.TensorProduct.ext'
  intro d c
  rw [scalarTensorMap_tmul,coefficientStageScalarMapExtension_one_tmul]
  change (d ⊗ₜ[R] (1 : B)) * (1 ⊗ₜ[R] f c) = d ⊗ₜ[R] f c
  simp

end VasiuICM
#print axioms VasiuICM.coefficientStageScalarMapExtension_trans
#print axioms VasiuICM.coefficientStageScalarMapExtension_equiv_bijective

#print axioms VasiuICM.coefficientStageScalarMapExtension_tensorMap
