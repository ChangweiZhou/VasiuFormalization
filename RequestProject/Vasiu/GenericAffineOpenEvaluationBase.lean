import RequestProject.Vasiu.GenericAffineOpenEvaluationRestriction

/-! Equality of literal generic scalar maps on two affine charts over the
same base. Both are computed from their actual scheme structure morphisms. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension
variable {X : Scheme.{u}} [IsIntegral X]
  {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  (p : X ⟶ Spec (CommRingCat.of R))
  (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
  (k : Spec (CommRingCat.of B) ⟶ X) [IsOpenImmersion k]
  [Nonempty (Spec (CommRingCat.of A))] [Nonempty (Spec (CommRingCat.of B))]

theorem genericAffineOpenEvaluation_base
    (a : R →+* A) (b : R →+* B)
    (ha : j ≫ p = Spec.map (CommRingCat.ofHom a))
    (hb : k ≫ p = Spec.map (CommRingCat.ofHom b)) :
    (genericAffineOpenEvaluation j).comp a = (genericAffineOpenEvaluation k).comp b := by
  letI : _root_.IsReduced A :=
    (affine_isReduced_iff (CommRingCat.of A)).mp (isReduced_of_isOpenImmersion j)
  letI : _root_.IsReduced B :=
    (affine_isReduced_iff (CommRingCat.of B)).mp (isReduced_of_isOpenImmersion k)
  have he : CommRingCat.ofHom ((genericAffineOpenEvaluation j).comp a) =
      CommRingCat.ofHom ((genericAffineOpenEvaluation k).comp b) := by
    apply Spec.map_injective
    simp only [CommRingCat.ofHom_comp, Spec.map_comp, genericAffineOpenEvaluation_spec]
    rw [← ha, ← hb, ← Category.assoc, ← Category.assoc,
      genericPointLiftToNonemptyOpen_fac, genericPointLiftToNonemptyOpen_fac]
  exact congrArg (fun f => f.hom) he

end VasiuICM.RationalExtension
#print axioms VasiuICM.RationalExtension.genericAffineOpenEvaluation_base
