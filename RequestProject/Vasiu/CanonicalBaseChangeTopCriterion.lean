-- Literal canonical BC section map, not an
-- arbitrary isomorphism between its source and target.
import RequestProject.Vasiu.TrivializedSheafTensorSections
import RequestProject.Vasiu.CanonicalBaseChangeSectionReadback

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
open Scheme.Modules
variable {X S Y T : Scheme.{u}}
  (p : X ⟶ S) (q : Y ⟶ T) (f : Y ⟶ X) (g : T ⟶ S)
  (h : f ≫ p = q ≫ g)

/-- A true source sheaf trivialization and a literal H0 tensor comparison
identify the canonical map itself as bijective on top sections. -/
theorem pushforwardBaseChangeHom_top_bijective_of_tensor_comparison
    (M : X.Modules) {ι : Type u} [Fintype ι]
    (J : (Scheme.Modules.pushforward p).obj M ≅
      SheafOfModules.free (R := S.ringCatSheaf) ι) :
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := g.appTop.hom.toAlgebra
    ∀ (E : Γ(T,⊤) ⊗[Γ(S,⊤)] Γ((Scheme.Modules.pushforward p).obj M,⊤) ≃ₗ[Γ(T,⊤)]
      Γ((Scheme.Modules.pushforward q).obj ((Scheme.Modules.pullback f).obj M),⊤)),
    (∀ d s, E (d ⊗ₜ[Γ(S,⊤)] s) = q.appTop.hom d •
      (show Γ((Scheme.Modules.pullback f).obj M,⊤) from
        pullbackLocalSection f (L := M) (U := ⊤) (s : Γ(M,⊤)))) →
    Function.Bijective (Hom.app (pushforwardBaseChangeHom p q f g h M) ⊤) := by
  letI : Algebra Γ(S,⊤) Γ(T,⊤) := g.appTop.hom.toAlgebra
  intro E hE
  obtain ⟨G,hG⟩ := exists_trivializedSheaf_tensor_sections g
    ((Scheme.Modules.pushforward p).obj M) J
  let β := Hom.app (pushforwardBaseChangeHom p q f g h M) ⊤
  have hcomp (x : Γ(T,⊤) ⊗[Γ(S,⊤)] Γ((Scheme.Modules.pushforward p).obj M,⊤)) :
      β (G x) = E x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero G]; exact ((ConcreteCategory.hom β).map_zero).trans (map_zero E).symm
    | tmul d s =>
      rw [hG,hE]
      exact pushforwardBaseChangeHom_top p q f g h M d s
    | add x y hx hy => simp only [map_add,hx,hy]
  constructor
  · intro x y hxy
    obtain ⟨x,rfl⟩ := G.surjective x
    obtain ⟨y,rfl⟩ := G.surjective y
    exact congrArg G (E.injective ((hcomp x).symm.trans (hxy.trans (hcomp y))))
  · intro y
    exact ⟨G (E.symm y),(hcomp _).trans (E.apply_symm_apply y)⟩

end VasiuICM

#print axioms VasiuICM.pushforwardBaseChangeHom_top_bijective_of_tensor_comparison
