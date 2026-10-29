import RequestProject.Vasiu.GenericAffineOpenEvaluation

/-! Literal scalar restriction between two actual affine opens preserves
the native generic evaluation. This is proved by the same open embeddings. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension
variable {X : Scheme.{u}} [IsIntegral X]
  {A B : Type u} [CommRing A] [CommRing B] [_root_.IsReduced A] [_root_.IsReduced B]
  (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
  (k : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion k]
  [Nonempty (Spec (CommRingCat.of A))] [Nonempty (Spec (CommRingCat.of B))]

theorem genericAffineOpenEvaluation_comp (r : A →+* B)
    (hr : Spec.map (CommRingCat.ofHom r) ≫ j = k) :
    (genericAffineOpenEvaluation k).comp r = genericAffineOpenEvaluation j := by
  have he : CommRingCat.ofHom ((genericAffineOpenEvaluation k).comp r) =
      CommRingCat.ofHom (genericAffineOpenEvaluation j) := by
    apply Spec.map_injective
    apply (cancel_mono j).mp
    simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
      genericAffineOpenEvaluation_spec]
    rw [hr, genericPointLiftToNonemptyOpen_fac, genericPointLiftToNonemptyOpen_fac]
  exact congrArg (fun f => f.hom) he

end VasiuICM.RationalExtension
#print axioms VasiuICM.RationalExtension.genericAffineOpenEvaluation_comp
