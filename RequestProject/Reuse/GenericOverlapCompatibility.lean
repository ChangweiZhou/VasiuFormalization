import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/- Compatibility follows only from two projection
   triangles between genuine intersection isomorphisms. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe v u
variable {𝒞 : Type u} [Category.{v} 𝒞] [HasPullbacks 𝒞]
  {Na Nb Qa Qb X Y T : 𝒞}
  (na : Na ⟶ X) (nb : Nb ⟶ X) (qa : Qa ⟶ Y) (qb : Qb ⟶ Y)
  (ea : Na ≅ Qa) (eb : Nb ≅ Qb)
  (theta : T ≅ pullback na nb) (psi : T ≅ pullback qa qb)
  (ha : theta.hom ≫ pullback.fst na nb ≫ ea.hom = psi.hom ≫ pullback.fst qa qb)
  (hb : theta.hom ≫ pullback.snd na nb ≫ eb.hom = psi.hom ≫ pullback.snd qa qb)

include ha hb

/-- The local forward maps agree on the literal native intersection. -/
theorem overlap_forward_compatibility :
    pullback.fst na nb ≫ ea.hom ≫ qa =
      pullback.snd na nb ≫ eb.hom ≫ qb := by
  apply (cancel_epi theta.hom).1
  calc
    theta.hom ≫ pullback.fst na nb ≫ ea.hom ≫ qa =
        psi.hom ≫ pullback.fst qa qb ≫ qa := by
      simpa only [Category.assoc] using! congrArg (fun f => f ≫ qa) ha
    _ = psi.hom ≫ pullback.snd qa qb ≫ qb := by
      rw [pullback.condition]
    _ = theta.hom ≫ pullback.snd na nb ≫ eb.hom ≫ qb := by
      simpa only [Category.assoc] using! (congrArg (fun f => f ≫ qb) hb).symm

/-- The local inverse maps agree on the literal source intersection. -/
theorem overlap_inverse_compatibility :
    pullback.fst qa qb ≫ ea.inv ≫ na =
      pullback.snd qa qb ≫ eb.inv ≫ nb := by
  have hai : psi.hom ≫ pullback.fst qa qb ≫ ea.inv =
      theta.hom ≫ pullback.fst na nb := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using!
      (congrArg (fun f => f ≫ ea.inv) ha).symm
  have hbi : psi.hom ≫ pullback.snd qa qb ≫ eb.inv =
      theta.hom ≫ pullback.snd na nb := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using!
      (congrArg (fun f => f ≫ eb.inv) hb).symm
  apply (cancel_epi psi.hom).1
  calc
    psi.hom ≫ pullback.fst qa qb ≫ ea.inv ≫ na =
        theta.hom ≫ pullback.fst na nb ≫ na := by
      simpa only [Category.assoc] using! congrArg (fun f => f ≫ na) hai
    _ = theta.hom ≫ pullback.snd na nb ≫ nb := by
      rw [pullback.condition]
    _ = psi.hom ≫ pullback.snd qa qb ≫ eb.inv ≫ nb := by
      simpa only [Category.assoc] using! (congrArg (fun f => f ≫ nb) hbi).symm

end VasiuICM
#print axioms VasiuICM.overlap_forward_compatibility
#print axioms VasiuICM.overlap_inverse_compatibility
