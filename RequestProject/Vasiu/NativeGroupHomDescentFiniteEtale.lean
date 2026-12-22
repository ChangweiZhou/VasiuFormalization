import RequestProject.Vasiu.NativeMonHomDescentTensorEpi
import RequestProject.Vasiu.FiniteEtaleOverProductCover
import RequestProject.Crystalline.GroupSchemeOver

/-! Native group-homomorphism descent along an actual étale surjective map.
The required tensor-square epimorphism is produced on the literal scheme
product, not an additional hypothesis. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme} (G H K : CommGroupSchemeOver S)

theorem isMonHom_of_comp_etale_surjective
    (q : G.overObj ⟶ H.overObj) (f : H.overObj ⟶ K.overObj)
    [IsMonHom q] [IsMonHom (q ≫ f)] [Etale q.left] [Surjective q.left] : IsMonHom f := by
  have ht : (q ⊗ₘ q).left =
      finiteEtaleOverProductMap G.hom G.hom H.hom H.hom q.left q.left (Over.w q) (Over.w q) := by
    rw [Over.tensorHom_left]
    rfl
  letI : Epi (q ⊗ₘ q).left := by
    rw [ht]
    infer_instance
  letI : Epi (q ⊗ₘ q) := Over.epi_of_epi_left _
  exact nativeIsMonHom_of_comp_tensor_epi q f

#print axioms isMonHom_of_comp_etale_surjective
end VasiuICM.CommGroupSchemeOver
