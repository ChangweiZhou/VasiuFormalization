import RequestProject.Vasiu.FiniteEtaleOverProductCover
import RequestProject.Crystalline.GroupSchemeOver

/-! Group-homomorphism descent along an actual étale surjective cover.
No target law or composite homomorphism property is silently inferred. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
namespace VasiuICM
universe u v
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
variable {G H K : C} [GrpObj G] [GrpObj H] [GrpObj K]

theorem native_isMonHom_of_comp (f : G ⟶ H) (g : H ⟶ K)
    [IsMonHom f] [IsMonHom (f ≫ g)] [Epi (f ⊗ₘ f)] : IsMonHom g := by
  constructor
  · rw [← IsMonHom.one_hom f,Category.assoc,IsMonHom.one_hom (f ≫ g)]
  · apply (cancel_epi (f ⊗ₘ f)).mp
    rw [← Category.assoc,← IsMonHom.mul_hom f,Category.assoc,
      IsMonHom.mul_hom (f ≫ g),← tensorHom_comp_tensorHom,Category.assoc]

theorem overTensorHom_epi_of_etale_surjective {S : Scheme} {X Y : Over S}
    (f : X ⟶ Y) [Etale f.left] [Surjective f.left] : Epi (f ⊗ₘ f) := by
  haveI : Epi (f ⊗ₘ f).left := by
    rw [Over.tensorHom_left]
    change Epi (finiteEtaleOverProductMap X.hom X.hom Y.hom Y.hom
      f.left f.left (Over.w f) (Over.w f))
    infer_instance
  exact Over.epi_of_epi_left (f ⊗ₘ f)

end VasiuICM
#print axioms VasiuICM.native_isMonHom_of_comp
#print axioms VasiuICM.overTensorHom_epi_of_etale_surjective
